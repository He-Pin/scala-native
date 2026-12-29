#if defined(SCALANATIVE_GC_HELIX)

#include "HelixDeferredRoots.h"
#include "shared/Log.h"
#include "shared/MemoryMap.h"
#include <stdatomic.h>
#include <string.h>

// Words of the arena that a worker claims at once.
#define HELIX_DEFERRED_CHUNK_WORDS ((size_t)2048U)
#define HELIX_DEFERRED_MAX_PROBES ((size_t)128U)
#define HELIX_DEFERRED_MIN_OWNERS ((size_t)4096U)
#define HELIX_DEFERRED_MIN_ARENA_BYTES ((size_t)4U << 20U)
#if SIZE_MAX > UINT32_MAX
#define HELIX_DEFERRED_MAX_ARENA_BYTES ((size_t)16U << 30U)
#else
#define HELIX_DEFERRED_MAX_ARENA_BYTES ((size_t)32U << 20U)
#endif
#define HELIX_DEFERRED_MAX_FAULT_IN_BYTES ((size_t)64U << 20U)

static void unmapTables(HelixDeferredRoots *roots) {
    void *mapping = roots->mapping;
    const size_t bytes = roots->mappingBytes;
    // Cleared first: a child that is forked in between must not unmap the range
    // again, which something else may use by then.
    roots->mapping = NULL;
    roots->mappingBytes = 0U;
    atomic_signal_fence(memory_order_seq_cst);
    if (mapping != NULL) {
        (void)memoryUnmap(mapping, bytes);
    }
}

static void faultIn(void *start, size_t bytes, size_t pageSize) {
    volatile uint8_t *bytesStart = (volatile uint8_t *)start;
    for (size_t at = 0U; at < bytes; at += pageSize) {
        bytesStart[at] = 0U;
    }
}

void HelixDeferredRoots_Prepare(HelixHeap *heap) {
    HelixDeferredRoots *roots = &heap->deferredRoots;
    roots->owners = NULL;
    unmapTables(roots);
    // Without virtual memory the tables would take their full size at once.
    if (!heap->backingStore->supportsVirtualOvercommit) {
        return;
    }

    const size_t specials = atomic_load_explicit(&heap->specialObjectCountHint,
                                                 memory_order_relaxed);
    size_t ownerCap = HELIX_DEFERRED_MIN_OWNERS;
    while (ownerCap < 2U * specials) {
        ownerCap *= 2U;
    }
    const size_t committedBytes = (size_t)HelixHeap_CommittedRegions(heap)
                                  << heap->regionShift;
    size_t arenaBytes =
        committedBytes / 8U * (sizeof(uintptr_t) / 4U) + specials * 1024U;
    if (arenaBytes < HELIX_DEFERRED_MIN_ARENA_BYTES) {
        arenaBytes = HELIX_DEFERRED_MIN_ARENA_BYTES;
    }
    if (arenaBytes > HELIX_DEFERRED_MAX_ARENA_BYTES) {
        arenaBytes = HELIX_DEFERRED_MAX_ARENA_BYTES;
    }
    const size_t pageSize = memoryPageSize();
    const size_t ownerBytes =
        (ownerCap * sizeof(HelixDeferredOwner) + pageSize - 1U) &
        ~(pageSize - 1U);
    arenaBytes &= ~(HELIX_DEFERRED_CHUNK_WORDS * sizeof(uintptr_t) - 1U);

    void *mapping = memoryMap(ownerBytes + arenaBytes);
    if (mapping == NULL) {
        return;
    }
    roots->mapping = mapping;
    roots->mappingBytes = ownerBytes + arenaBytes;
    if (!memoryCommit(mapping, ownerBytes)) {
        unmapTables(roots);
        return;
    }
    roots->arena = (uintptr_t *)((uint8_t *)mapping + ownerBytes);
    roots->arenaCap = arenaBytes / sizeof(uintptr_t);
    roots->arenaCommitted = 0U;
    roots->ownerCap = ownerCap;
    // Run index 0 stands for "none", so the first chunk stays unused.
    atomic_store_explicit(&roots->arenaTop, HELIX_DEFERRED_CHUNK_WORDS,
                          memory_order_relaxed);
    atomic_store_explicit(&roots->fallbacks, 0ULL, memory_order_relaxed);

    // Keep the page faults of the usual case out of the pause.
    faultIn(mapping, ownerBytes, pageSize);
    size_t expected = roots->lastArenaUsed + roots->lastArenaUsed / 4U;
    if (expected < 8U * specials) {
        expected = 8U * specials;
    }
    expected = (expected + HELIX_DEFERRED_CHUNK_WORDS - 1U) /
               HELIX_DEFERRED_CHUNK_WORDS * HELIX_DEFERRED_CHUNK_WORDS *
               sizeof(uintptr_t);
    if (expected > HELIX_DEFERRED_MAX_FAULT_IN_BYTES) {
        expected = HELIX_DEFERRED_MAX_FAULT_IN_BYTES;
    }
    if (expected > arenaBytes) {
        expected = arenaBytes;
    }
    if (expected > 0U && memoryCommit(roots->arena, expected)) {
        faultIn(roots->arena, expected, pageSize);
        roots->arenaCommitted = expected / sizeof(uintptr_t);
    }
    roots->owners = (HelixDeferredOwner *)mapping;
}

void HelixDeferredRoots_DisarmSTW(HelixHeap *heap) {
    HelixDeferredRoots *roots = &heap->deferredRoots;
    if (roots->owners == NULL) {
        return;
    }
    roots->owners = NULL;
    roots->lastArenaUsed =
        atomic_load_explicit(&roots->arenaTop, memory_order_relaxed);
}

void HelixDeferredRoots_Release(HelixHeap *heap) {
    HelixDeferredRoots *roots = &heap->deferredRoots;
    HelixDeferredRoots_DisarmSTW(heap);
    const uint64_t fallbacks =
        atomic_exchange_explicit(&roots->fallbacks, 0ULL, memory_order_relaxed);
    if (fallbacks > 0ULL) {
        GC_LOG_DEBUG("Helix Old mark: %llu referents of special objects "
                     "scanned as plain roots",
                     (unsigned long long)fallbacks);
    }
    unmapTables(roots);
}

void HelixDeferredRootsWriter_Init(HelixDeferredRootsWriter *writer,
                                   HelixRootObjectCallback onRoot,
                                   void *rootCtx) {
    memset(writer, 0, sizeof(*writer));
    writer->onRoot = onRoot;
    writer->rootCtx = rootCtx;
}

static inline size_t ownerSlot(const HelixDeferredRoots *roots,
                               uintptr_t addr) {
    return (size_t)(((uint64_t)addr * 0x9E3779B97F4A7C15ULL) >> 32U) &
           (roots->ownerCap - 1U);
}

static HelixDeferredOwner *findOwner(HelixDeferredRoots *roots, uintptr_t addr,
                                     bool insert) {
    size_t slot = ownerSlot(roots, addr);
    for (size_t probe = 0U; probe < HELIX_DEFERRED_MAX_PROBES; probe++) {
        HelixDeferredOwner *owner = &roots->owners[slot];
        uintptr_t cur =
            atomic_load_explicit(&owner->addr, memory_order_relaxed);
        if (cur == 0U) {
            if (!insert) {
                return NULL;
            }
            if (atomic_compare_exchange_strong_explicit(
                    &owner->addr, &cur, addr, memory_order_relaxed,
                    memory_order_relaxed)) {
                return owner;
            }
        }
        if (cur == addr) {
            return owner;
        }
        slot = (slot + 1U) & (roots->ownerCap - 1U);
    }
    return NULL;
}

// High bit on a run's link word (`roots->arena[run]`) marks that this run holds
// unresolved pre-TAMS Old/Humongous candidate addresses recorded by
// `HelixDeferredRoots_NoteRawOldWord` rather than already-resolved `Object *`
// pointers. Safe because `owner->firstRun` stores the untagged run index and
// `arenaCap` is always strictly below `HELIX_DEFERRED_RUN_RAW_TAG`.
#define HELIX_DEFERRED_RUN_RAW_TAG                                             \
    ((uintptr_t)1U << (sizeof(uintptr_t) * 8U - 1U))

// Ends the open run and links it to its owner. Its referents become plain
// roots if the owner has no place in the table.
static void closeRun(HelixHeap *heap, HelixDeferredRootsWriter *writer) {
    HelixDeferredRoots *roots = &heap->deferredRoots;
    const size_t run = writer->run;
    const bool isRaw = writer->runIsRaw;
    writer->run = 0U;
    writer->runIsRaw = false;
    HelixDeferredOwner *owner = findOwner(roots, writer->owner, true);
    if (UNLIKELY(owner == NULL)) {
        for (size_t i = run + 1U; i < writer->pos; i++) {
            uintptr_t w = roots->arena[i];
            Object *obj =
                isRaw ? HelixHeap_FindObjectContaining(heap, w) : (Object *)w;
            if (obj != NULL) {
                writer->onRoot(heap, obj, writer->rootCtx);
            }
        }
        atomic_fetch_add_explicit(&roots->fallbacks,
                                  (uint64_t)(writer->pos - run - 1U),
                                  memory_order_relaxed);
        writer->pos = run;
        return;
    }
    roots->arena[writer->pos++] = 0U;
    const uintptr_t rawTag = isRaw ? HELIX_DEFERRED_RUN_RAW_TAG : (uintptr_t)0U;
    uintptr_t next =
        atomic_load_explicit(&owner->firstRun, memory_order_relaxed);
    do {
        roots->arena[run] = next | rawTag;
    } while (!atomic_compare_exchange_weak_explicit(
        &owner->firstRun, &next, (uintptr_t)run, memory_order_release,
        memory_order_relaxed));
}

// Starts a run with room for at least one referent.
static bool openRun(HelixDeferredRoots *roots,
                    HelixDeferredRootsWriter *writer) {
    if (writer->end - writer->pos < 3U) {
        writer->pos = 0U;
        writer->end = 0U;
        // Checked first, so that the index can't wrap around.
        if (atomic_load_explicit(&roots->arenaTop, memory_order_relaxed) >=
            roots->arenaCap) {
            return false;
        }
        const size_t start = atomic_fetch_add_explicit(
            &roots->arenaTop, HELIX_DEFERRED_CHUNK_WORDS, memory_order_relaxed);
        if (start >= roots->arenaCap ||
            (start >= roots->arenaCommitted &&
             !memoryCommit(&roots->arena[start],
                           HELIX_DEFERRED_CHUNK_WORDS * sizeof(uintptr_t)))) {
            return false;
        }
        writer->pos = start;
        writer->end = start + HELIX_DEFERRED_CHUNK_WORDS;
    }
    writer->run = writer->pos++;
    return true;
}

static inline bool isInOldRegion(const HelixHeap *heap, const Object *obj) {
    const HelixRegionState state = (HelixRegionState)atomic_load_explicit(
        &heap->regions[HelixHeap_RegionIndex(heap, (uintptr_t)obj)].state,
        memory_order_relaxed);
    return state == HELIX_REGION_OLD || state == HELIX_REGION_HUMONGOUS_START;
}

bool HelixDeferredRoots_BeginOwner(HelixHeap *heap, Object *owner,
                                   HelixDeferredRootsWriter *writer) {
    if (heap->deferredRoots.owners == NULL || !isInOldRegion(heap, owner)) {
        return false;
    }
    writer->owner = (uintptr_t)owner;
    writer->runIsRaw = false;
    memset(writer->recent, 0, sizeof(writer->recent));
    return true;
}

void HelixDeferredRoots_NoteCallback(HelixHeap *heap, Object *obj,
                                     void *rawWriter) {
    HelixDeferredRootsWriter *writer = (HelixDeferredRootsWriter *)rawWriter;
    if (!isInOldRegion(heap, obj)) {
        writer->onRoot(heap, obj, writer->rootCtx);
        return;
    }
    const uintptr_t addr = (uintptr_t)obj;
    const size_t granule = HelixHeap_GranuleIndex(heap, addr);
    uintptr_t *recent = &writer->recent[granule % HELIX_DEFERRED_RECENT_COUNT];
    if (addr == writer->owner || *recent == addr) {
        return;
    }
    *recent = addr;
    // Already marked by another root.
    if (HelixBitmap_Test(&heap->liveBitmap, granule)) {
        return;
    }
    HelixDeferredRoots *roots = &heap->deferredRoots;
    // Every run needs a last word for its end; flush if switching from raw run.
    if (writer->run != 0U &&
        (writer->runIsRaw || writer->end - writer->pos < 2U)) {
        closeRun(heap, writer);
    }
    if (writer->run == 0U && UNLIKELY(!openRun(roots, writer))) {
        atomic_fetch_add_explicit(&roots->fallbacks, 1ULL,
                                  memory_order_relaxed);
        writer->onRoot(heap, obj, writer->rootCtx);
        return;
    }
    writer->runIsRaw = false;
    roots->arena[writer->pos++] = addr;
}

void HelixDeferredRoots_NoteRawOldWord(HelixHeap *heap, uintptr_t word,
                                       HelixDeferredRootsWriter *writer) {
    // PITFALL: Caller MUST guarantee `word` lies inside a committed
    // `HELIX_REGION_OLD`, `HELIX_REGION_HUMONGOUS_START`, or
    // `HELIX_REGION_HUMONGOUS_CONT` region with `word < r->tams`. Never pass
    // Young/Survivor words (which may relocate during Phase 1 Mark) or
    // post-TAMS Old words (which concurrent Young promotions may write).
    // Within `[base, tams)` of Old/Humongous regions, `allocBitmap` and object
    // headers are immutable until Final-Mark disarms `deferredRoots`, so
    // concurrent `HelixHeap_FindObjectContaining` resolution in `VisitSlow` is
    // 100% race-free while eliminating ~150k random DRAM misses inside
    // Init-Old-Mark STW.
    if (word == 0U || word == writer->owner) {
        return;
    }
    const size_t granule = HelixHeap_GranuleIndex(heap, word);
    uintptr_t *recent = &writer->recent[granule % HELIX_DEFERRED_RECENT_COUNT];
    if (*recent == word) {
        return;
    }
    *recent = word;
    HelixDeferredRoots *roots = &heap->deferredRoots;
    if (writer->run != 0U &&
        (!writer->runIsRaw || writer->end - writer->pos < 2U)) {
        closeRun(heap, writer);
    }
    if (writer->run == 0U && UNLIKELY(!openRun(roots, writer))) {
        atomic_fetch_add_explicit(&roots->fallbacks, 1ULL,
                                  memory_order_relaxed);
        Object *obj = HelixHeap_FindObjectContaining(heap, word);
        if (obj != NULL) {
            writer->onRoot(heap, obj, writer->rootCtx);
        }
        return;
    }
    writer->runIsRaw = true;
    roots->arena[writer->pos++] = word;
}

void HelixDeferredRoots_EndOwner(HelixHeap *heap,
                                 HelixDeferredRootsWriter *writer) {
    if (writer->run != 0U) {
        closeRun(heap, writer);
    }
}

void HelixDeferredRoots_VisitSlow(HelixHeap *heap, Object *owner,
                                  HelixRootObjectCallback visit, void *ctx) {
    HelixDeferredRoots *roots = &heap->deferredRoots;
    HelixDeferredOwner *entry = findOwner(roots, (uintptr_t)owner, false);
    if (entry == NULL) {
        return;
    }
    uintptr_t run =
        atomic_load_explicit(&entry->firstRun, memory_order_acquire);
    while (run != 0U) {
        const uintptr_t *word = &roots->arena[run];
        const uintptr_t hdr = *word++;
        const bool isRaw = (hdr & HELIX_DEFERRED_RUN_RAW_TAG) != 0U;
        run = hdr & ~HELIX_DEFERRED_RUN_RAW_TAG;
        if (isRaw) {
            for (; *word != 0U; word++) {
                Object *obj = HelixHeap_FindObjectContaining(heap, *word);
                if (obj != NULL) {
                    visit(heap, obj, ctx);
                }
            }
        } else {
            for (; *word != 0U; word++) {
                visit(heap, (Object *)*word, ctx);
            }
        }
    }
}

#endif

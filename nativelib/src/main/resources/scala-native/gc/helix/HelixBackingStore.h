#ifndef HELIX_BACKING_STORE_H
#define HELIX_BACKING_STORE_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

// =============================================================================
// Helix GC Pluggable Memory Backing Store (OS VM / Playdate & MCU No-MMU SRAM)
// =============================================================================
// Abstracts heap and metadata storage behind a cold-lifecycle vtable (zero
// indirection on GC barriers or allocation fast paths):
//   1. Default OS Virtual-Memory backend (`mmap` + macOS VM_MAKE_TAG + Linux
//      PR_SET_VMA_ANON_NAME/MADV_HUGEPAGE, or Windows VirtualAlloc).
//   2. Built-in No-MMU Contiguous SRAM Arena (`HelixBackingStore_InitArena`):
//      carves aligned, zeroed heap + metadata slices out of a single fixed
//      physical SRAM buffer (zero mmap, zero mprotect, zero madvise, zero
//      dynamic fragmentation).
//   3. Built-in Universal `realloc(ptr, size)` Adapter
//      (`HelixBackingStore_InitRealloc`): directly wraps embedded single-entry
//      allocators such as Playdate's `pd->system->realloc`, guarding against
//      `realloc(NULL, 0)` quirks and enforcing an optional hard byte budget.
//
// Define `-DSCALANATIVE_GC_HELIX_NO_MMU=1` at compile time for bare-metal /
// Playdate / MCU targets without an MMU, or install a custom store at runtime
// via `HelixBackingStore_SetDefault()` before `scalanative_GC_init()` /
// `HelixHeap_Init()`.

typedef void *(*HelixReallocFn)(void *userCtx, void *ptr, size_t size);

// Semantic virtual-memory classification for OS VM attribution (e.g. Apple
// Mach VM tags 247 / 248 / 249 in `vmmap`, `footprint`, and Instruments).
typedef enum HelixBackingKind {
    HELIX_BACKING_HEAP = 0,      // Object heap regions (tag 247)
    HELIX_BACKING_CORE_META = 1, // Resident core & young metadata (tag 248)
    HELIX_BACKING_CONC_META = 2, // Lazy Old mark/evac metadata (tag 249)
} HelixBackingKind;

// Fine-grained subsystem category for zero-allocation native memory footprint
// accounting across OS VM, No-MMU SRAM arena, and MCU realloc backends.
typedef enum HelixBackingCategory {
    HELIX_BACKING_CAT_HEAP_DATA = 0,          // Managed object heap regions
    HELIX_BACKING_CAT_REGION_TABLE = 1,       // Region descriptors & CSet
    HELIX_BACKING_CAT_CARD_TABLES = 2,        // Card & delta/snapshot tables
    HELIX_BACKING_CAT_MARK_ALLOC_BITMAPS = 3, // Alloc/pin/live/scanned bitmaps
    HELIX_BACKING_CAT_REMEMBERED_SETS = 4,    // CRDT & per-group RSets
    HELIX_BACKING_CAT_OTHER_METADATA = 5,     // Span queue/ring & aux tables
    HELIX_BACKING_CAT_COUNT = 6,
} HelixBackingCategory;

typedef struct HelixBackingStore {
    const char *name;
    // True for virtual-memory backends (mmap / VirtualAlloc) where reserving
    // `maxHeapSize` does not eagerly consume physical RAM; false for flat SRAM
    // / No-MMU backends where reserved bytes are immediately physical.
    bool supportsVirtualOvercommit;
    // True when OS page advising (`madvise` / `VirtualAlloc(MEM_RESET)`) and
    // `mprotect` are valid on reserved heap addresses; false on No-MMU targets.
    bool supportsPageRelease;
    // True when `reserve()` guarantees freshly returned bytes are zero-filled.
    bool returnsZeroedMemory;
    // Optional hard physical byte cap (0 = OS/unbounded).
    size_t maxPhysicalBytes;
    void *(*reserve)(void *ctx, size_t size, size_t alignment,
                     HelixBackingKind kind, bool thpEnabled, const char *tag,
                     void **outRawHandle, size_t *outRawSize);
    bool (*commit)(void *ctx, void *addr, size_t size);
    void (*unmap)(void *ctx, void *alignedAddr, size_t size, void *rawHandle,
                  size_t rawSize);
    void *ctx;
} HelixBackingStore;

// Tracked allocation record stored inside `HelixHeap` so `HelixHeap_Shutdown`
// unmaps every heap and metadata slice cleanly (critical on 32-bit 2-3 GiB VA
// spaces and bounded No-MMU SRAM arenas). `tag` always points to a static
// string literal (zero dynamic allocation).
typedef struct HelixBackingMapping {
    void *alignedAddr;
    size_t size;
    void *rawHandle;
    size_t rawSize;
    const char *tag;
    HelixBackingCategory category;
} HelixBackingMapping;

// 1 heap + 5 core + 1 young + 12 old + 32 groupRSets = 51 max mappings.
#define HELIX_MAX_BACKING_MAPPINGS 64U

// Apple Mach VM user tags (240..255 application range) for `vmmap`,
// `footprint`, and Xcode Instruments Allocations / VM Tracker attribution:
//   247: Managed object heap regions (incl. Stage-2 CLEAN MAP_FIXED remaps)
//   248: Resident core & Young metadata (regions/cset/cards/alloc/pin/snapshot)
//   249: Lazy Old concurrent mark/evac metadata (live/scanned/span/CRDT/RSets)
#define HELIX_VM_TAG_HEAP 247U
#define HELIX_VM_TAG_METADATA 248U
#define HELIX_VM_TAG_CONC_METADATA 249U

// State for the built-in No-MMU Contiguous SRAM Arena backend.
typedef struct HelixBackingArena {
    uint8_t *base;
    size_t capacityBytes;
    size_t usedBytes;
    size_t peakUsedBytes;
    size_t activeAllocCount;
    size_t totalReserves;
    size_t totalUnmaps;
} HelixBackingArena;

// State for the built-in Playdate / MCU universal `realloc(ptr, size)` backend.
typedef struct HelixBackingReallocCtx {
    HelixReallocFn reallocFn;
    void *userCtx;
    size_t maxBudgetBytes;
    size_t activeBytes;
    size_t peakBytes;
    size_t activeAllocCount;
    size_t totalReserves;
    size_t totalUnmaps;
} HelixBackingReallocCtx;

// Default backing store for the current build (`mmap`/`VirtualAlloc` normally,
// or stdlib `realloc` when `-DSCALANATIVE_GC_HELIX_NO_MMU=1` is defined).
const HelixBackingStore *HelixBackingStore_DefaultOS(void);

// Override or restore (`store == NULL`) the active backing store used by
// subsequent `HelixHeap_Init()` calls.
#ifdef SCALANATIVE_HELIX_COMPRESSED_ZERO_BASE
// The part of `size` for which the operating system has a free range that
// zero-based references reach. Other stores place the heap themselves.
size_t HelixBackingStore_FitHeap(const HelixBackingStore *store, size_t size,
                                 size_t alignment);
#endif
void HelixBackingStore_SetDefault(const HelixBackingStore *store);
const HelixBackingStore *HelixBackingStore_GetDefault(void);

// Initialize a contiguous pre-allocated / static SRAM arena backing store.
bool HelixBackingStore_InitArena(HelixBackingStore *outStore,
                                 HelixBackingArena *arena, void *buffer,
                                 size_t capacityBytes);

// Initialize a Playdate-style universal `realloc(ptr, size)` backing store
// (`reallocFn == NULL` uses C stdlib `realloc`; `maxBudgetBytes == 0` disables
// the soft cap).
bool HelixBackingStore_InitRealloc(HelixBackingStore *outStore,
                                   HelixBackingReallocCtx *rctx,
                                   HelixReallocFn reallocFn, void *userCtx,
                                   size_t maxBudgetBytes);

// Pure budget helper: given a bounded No-MMU physical SRAM arena `arenaBytes`
// and target `regionSize`, returns the largest region-aligned GC heap size
// that leaves room inside `arenaBytes` for all core, Young, Old, CRDT, and
// active group-RSet metadata plus alignment slack.
size_t HelixBackingStore_RecommendedHeapBytesForArena(size_t arenaBytes,
                                                      size_t regionSize);

#endif // HELIX_BACKING_STORE_H

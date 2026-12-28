#if defined(__linux__) && !defined(_GNU_SOURCE)
#define _GNU_SOURCE 1
#endif

#include <stdint.h>
#if defined(SCALANATIVE_GC_HELIX)

#include "HelixBackingStore.h"
#include "HelixConstants.h"
#include "HelixHeap.h"
#include "shared/Log.h"
#include "shared/MemoryInfo.h"
#include "shared/MemoryMap.h"
#include <errno.h>
#include <stdatomic.h>
#include <stdlib.h>
#include <string.h>

#if !defined(SCALANATIVE_GC_HELIX_NO_MMU)
#ifdef _WIN32
#ifndef WIN32_LEAN_AND_MEAN
#define WIN32_LEAN_AND_MEAN
#endif
#include <windows.h>
#else
#include <sys/mman.h>
#include <unistd.h>
#endif
#ifdef __APPLE__
#include <mach/vm_statistics.h>
#endif
#ifdef __linux__
#include <sys/prctl.h>
#ifndef PR_SET_VMA
#define PR_SET_VMA 0x53564d41
#endif
#ifndef PR_SET_VMA_ANON_NAME
#define PR_SET_VMA_ANON_NAME 0
#endif
#endif
#endif // !SCALANATIVE_GC_HELIX_NO_MMU

// =============================================================================
// 1. OS Virtual-Memory Backing Store (Linux / macOS / BSD / Windows)
// =============================================================================
#if !defined(SCALANATIVE_GC_HELIX_NO_MMU)
static void helixBsTagAnonVma(void *addr, size_t len, const char *name) {
#ifdef __linux__
    if (addr == NULL || len == 0U || name == NULL) {
        return;
    }
    int savedErrno = errno;
    (void)prctl(PR_SET_VMA, (unsigned long)PR_SET_VMA_ANON_NAME,
                (unsigned long)(uintptr_t)addr, (unsigned long)len,
                (unsigned long)(uintptr_t)name);
    errno = savedErrno;
#else
    (void)addr;
    (void)len;
    (void)name;
#endif
}

static void helixBsHintHugePages(void *addr, size_t thpLen) {
#if defined(__linux__) && defined(MADV_HUGEPAGE)
    if (addr == NULL || thpLen < HELIX_THP_PAGE_SIZE) {
        return;
    }
    if (((uintptr_t)addr & (HELIX_THP_PAGE_SIZE - 1U)) != 0U) {
        return;
    }
    int savedErrno = errno;
    (void)madvise(addr, thpLen, MADV_HUGEPAGE);
    errno = savedErrno;
#else
    (void)addr;
    (void)thpLen;
#endif
}

#if defined(__APPLE__) && defined(VM_MAKE_TAG)
static unsigned int helixBackingVmTag(HelixBackingKind kind) {
    switch (kind) {
    case HELIX_BACKING_HEAP:
        return (unsigned int)HELIX_VM_TAG_HEAP;
    case HELIX_BACKING_CONC_META:
        return (unsigned int)HELIX_VM_TAG_CONC_METADATA;
    case HELIX_BACKING_CORE_META:
    default:
        return (unsigned int)HELIX_VM_TAG_METADATA;
    }
}
#endif

static void *helixBsMapTagged(size_t size, HelixBackingKind kind) {
#if defined(__APPLE__) && defined(VM_MAKE_TAG)
    unsigned int tag = helixBackingVmTag(kind);
    int savedErrno = errno;
#ifdef __clang_analyzer__
    // Apple's documented MAP_ANON VM tag uses bit 31 in `fd`, which triggers a
    // false positive in unix.StdCLibraryFunctions; pass `-1` strictly under CSA
    // so the rest of `HelixBackingStore.c` remains fully checked.
    (void)tag;
    int mmapFd = -1;
#else
    int mmapFd = (int)VM_MAKE_TAG(tag);
#endif
    void *p = mmap(NULL, size, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON,
                   mmapFd, 0);
    if (LIKELY(p != MAP_FAILED)) {
        errno = savedErrno;
        return p;
    }
    errno = savedErrno;
#else
    (void)kind;
#endif
    return (void *)memoryMap(size);
}

#ifdef SCALANATIVE_HELIX_COMPRESSED_ZERO_BASE
#ifndef MAP_FIXED_NOREPLACE
#define MAP_FIXED_NOREPLACE 0x100000
#endif
// Maps the heap where zero-based references reach it: at the lowest free
// range from 2 GiB up. In a position dependent process nothing else is mapped
// there, because the kernel places libraries and stacks far above.
static void *helixBsMapLowHeap(size_t size, size_t alignment) {
    const uintptr_t end = (uintptr_t)HELIX_COMPRESSED_HEAP_END_ENC
                          << HELIX_COMPRESSED_SHIFT;
    const uintptr_t minStep = (uintptr_t)64U << 20U;
    const uintptr_t step = alignment > minStep ? alignment : minStep;
    int savedErrno = errno;
    for (uintptr_t at = Helix_AlignUp(HELIX_COMPRESSED_HEAP_MIN_ADDR, step);
         at < end && size <= end - at; at += step) {
        void *mem = mmap((void *)at, size, PROT_READ | PROT_WRITE,
                         MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE |
                             MAP_FIXED_NOREPLACE,
                         -1, 0);
        if (mem == (void *)at) {
            errno = savedErrno;
            return mem;
        }
        // Kernels before 4.17 take the address as a hint only.
        if (mem != MAP_FAILED) {
            (void)munmap(mem, size);
        }
    }
    errno = savedErrno;
    return NULL;
}
#endif

static void *helixOsReserve(void *ctx, size_t size, size_t alignment,
                            HelixBackingKind kind, bool thpEnabled,
                            const char *tag, void **outRawHandle,
                            size_t *outRawSize) {
    (void)ctx;
    size_t pageSize = (size_t)getPageSize();
    if (pageSize == 0U) {
        pageSize = 4096U;
    }
    size_t rounded = 0U;
    size_t effAlign = 0U;
    size_t thpLen = 0U;
    if (!HelixHeap_ResolveThpMapping(size, alignment, pageSize, thpEnabled,
                                     &rounded, &effAlign, &thpLen)) {
        return NULL;
    }
#ifdef SCALANATIVE_HELIX_COMPRESSED_ZERO_BASE
    if (kind == HELIX_BACKING_HEAP) {
        void *mem = helixBsMapLowHeap(rounded, effAlign);
        if (mem == NULL) {
            GC_LOG_ERROR(
                "Helix GC: no free range of %zu MiB between 2 and %zu GiB for "
                "a heap with zero-based references; lower "
                "GC_MAXIMUM_HEAP_SIZE or rebuild with "
                "GC_HELIX_ZERO_BASED_REFS=0 (needed with a sanitizer)",
                rounded >> 20,
                ((size_t)HELIX_COMPRESSED_HEAP_END_ENC
                 << HELIX_COMPRESSED_SHIFT) >>
                    30);
            return NULL;
        }
        helixBsTagAnonVma(mem, rounded, tag);
        helixBsHintHugePages(mem, thpLen);
        if (outRawHandle != NULL)
            *outRawHandle = mem;
        if (outRawSize != NULL)
            *outRawSize = rounded;
        return mem;
    }
#endif
    if (effAlign <= pageSize) {
        void *mem = helixBsMapTagged(rounded, kind);
        if (mem == NULL) {
            return NULL;
        }
        helixBsTagAnonVma(mem, rounded, tag);
        helixBsHintHugePages(mem, thpLen);
        if (outRawHandle != NULL)
            *outRawHandle = mem;
        if (outRawSize != NULL)
            *outRawSize = rounded;
        return mem;
    }
    size_t allocSize = rounded + effAlign;
    if (allocSize < rounded) {
        return NULL;
    }
    void *raw = helixBsMapTagged(allocSize, kind);
    if (raw == NULL) {
        return NULL;
    }
    uintptr_t rawAddr = (uintptr_t)raw;
    uintptr_t aligned =
        (rawAddr + (effAlign - 1U)) & ~(uintptr_t)(effAlign - 1U);
    if (aligned < rawAddr ||
        (size_t)(aligned - rawAddr) > allocSize - rounded) {
        (void)memoryUnmap(raw, allocSize);
        return NULL;
    }
#ifndef _WIN32
    size_t prefix = (size_t)(aligned - rawAddr);
    size_t suffix = allocSize - prefix - rounded;
    if (prefix > 0U) {
        (void)munmap((void *)rawAddr, prefix);
    }
    if (suffix > 0U) {
        (void)munmap((void *)(aligned + rounded), suffix);
    }
    if (outRawHandle != NULL)
        *outRawHandle = (void *)aligned;
    if (outRawSize != NULL)
        *outRawSize = rounded;
#else
    if (outRawHandle != NULL)
        *outRawHandle = raw;
    if (outRawSize != NULL)
        *outRawSize = allocSize;
#endif
    void *result = (void *)aligned;
    helixBsTagAnonVma(result, rounded, tag);
    helixBsHintHugePages(result, thpLen);
    return result;
}

static bool helixOsCommit(void *ctx, void *addr, size_t size) {
    (void)ctx;
#ifdef _WIN32
    return memoryCommit(addr, size);
#else
    (void)addr;
    (void)size;
    return true;
#endif
}

static void helixOsUnmap(void *ctx, void *alignedAddr, size_t size,
                         void *rawHandle, size_t rawSize) {
    (void)ctx;
    void *target = (rawHandle != NULL) ? rawHandle : alignedAddr;
    size_t unmapLen = (rawSize > 0U) ? rawSize : size;
    if (target == NULL || unmapLen == 0U) {
        return;
    }
    (void)memoryUnmap(target, unmapLen);
}

static const HelixBackingStore helixOsBackingStore = {
    .name = "os-vm",
    .supportsVirtualOvercommit = true,
    .supportsPageRelease = true,
    .returnsZeroedMemory = true,
    .maxPhysicalBytes = 0U,
    .reserve = helixOsReserve,
    .commit = helixOsCommit,
    .unmap = helixOsUnmap,
    .ctx = NULL,
};
#endif // !SCALANATIVE_GC_HELIX_NO_MMU

// =============================================================================
// 2. Built-in No-MMU Contiguous SRAM Arena Backing Store
// =============================================================================
static bool helixIsPowerOfTwo(size_t v) {
    return v != 0U && (v & (v - 1U)) == 0U;
}

static void *helixArenaReserve(void *ctx, size_t size, size_t alignment,
                               HelixBackingKind kind, bool thpEnabled,
                               const char *tag, void **outRawHandle,
                               size_t *outRawSize) {
    (void)kind;
    (void)thpEnabled;
    (void)tag;
    HelixBackingArena *arena = (HelixBackingArena *)ctx;
    if (arena == NULL || arena->base == NULL || size == 0U) {
        return NULL;
    }
    size_t effAlign = alignment;
    if (effAlign < sizeof(uint64_t)) {
        effAlign = sizeof(uint64_t);
    }
    if (!helixIsPowerOfTwo(effAlign)) {
        return NULL;
    }
    uintptr_t baseAddr = (uintptr_t)arena->base;
    uintptr_t curAddr = baseAddr + arena->usedBytes;
    uintptr_t endAddr = baseAddr + arena->capacityBytes;
    if (curAddr < baseAddr || endAddr < baseAddr) {
        return NULL;
    }
    uintptr_t aligned =
        (curAddr + (effAlign - 1U)) & ~(uintptr_t)(effAlign - 1U);
    if (aligned < curAddr || aligned > endAddr) {
        return NULL;
    }
    if (size > (size_t)(endAddr - aligned)) {
        return NULL;
    }
    size_t nextUsed = (size_t)((aligned + size) - baseAddr);
    arena->usedBytes = nextUsed;
    if (nextUsed > arena->peakUsedBytes) {
        arena->peakUsedBytes = nextUsed;
    }
    arena->activeAllocCount++;
    arena->totalReserves++;
    memset((void *)aligned, 0, size);
    if (outRawHandle != NULL)
        *outRawHandle = (void *)aligned;
    if (outRawSize != NULL)
        *outRawSize = size;
    return (void *)aligned;
}

static bool helixNoMmuCommit(void *ctx, void *addr, size_t size) {
    (void)ctx;
    (void)addr;
    (void)size;
    return true;
}

static void helixArenaUnmap(void *ctx, void *alignedAddr, size_t size,
                            void *rawHandle, size_t rawSize) {
    (void)size;
    (void)rawHandle;
    (void)rawSize;
    HelixBackingArena *arena = (HelixBackingArena *)ctx;
    if (arena == NULL || alignedAddr == NULL || arena->activeAllocCount == 0U) {
        return;
    }
    arena->activeAllocCount--;
    arena->totalUnmaps++;
    if (arena->activeAllocCount == 0U) {
        arena->usedBytes = 0U;
    }
}

bool HelixBackingStore_InitArena(HelixBackingStore *outStore,
                                 HelixBackingArena *arena, void *buffer,
                                 size_t capacityBytes) {
    if (outStore == NULL || arena == NULL || buffer == NULL ||
        capacityBytes < ((size_t)256U << 10)) {
        return false;
    }
    memset(arena, 0, sizeof(*arena));
    arena->base = (uint8_t *)buffer;
    arena->capacityBytes = capacityBytes;
    outStore->name = "no-mmu-arena";
    outStore->supportsVirtualOvercommit = false;
    outStore->supportsPageRelease = false;
    outStore->returnsZeroedMemory = true;
    outStore->maxPhysicalBytes = capacityBytes;
    outStore->reserve = helixArenaReserve;
    outStore->commit = helixNoMmuCommit;
    outStore->unmap = helixArenaUnmap;
    outStore->ctx = arena;
    return true;
}

// =============================================================================
// 3. Built-in Playdate / MCU Universal `realloc(ptr, size)` Backing Store
// =============================================================================
static void *helixStdlibReallocAdapter(void *userCtx, void *ptr, size_t size) {
    (void)userCtx;
    if (size == 0U) {
        if (ptr != NULL) {
            free(ptr);
        }
        return NULL;
    }
    return realloc(ptr, size);
}

static void *helixReallocReserve(void *ctx, size_t size, size_t alignment,
                                 HelixBackingKind kind, bool thpEnabled,
                                 const char *tag, void **outRawHandle,
                                 size_t *outRawSize) {
    (void)kind;
    (void)thpEnabled;
    (void)tag;
    HelixBackingReallocCtx *rctx = (HelixBackingReallocCtx *)ctx;
    if (rctx == NULL || size == 0U) {
        return NULL;
    }
    HelixReallocFn fn =
        (rctx->reallocFn != NULL) ? rctx->reallocFn : helixStdlibReallocAdapter;
    size_t effAlign = alignment;
    if (effAlign < sizeof(uint64_t)) {
        effAlign = sizeof(uint64_t);
    }
    if (!helixIsPowerOfTwo(effAlign)) {
        return NULL;
    }
    size_t allocSize = size + effAlign;
    if (allocSize < size) {
        return NULL;
    }
    if (rctx->maxBudgetBytes > 0U &&
        (allocSize > rctx->maxBudgetBytes ||
         rctx->activeBytes > rctx->maxBudgetBytes - allocSize)) {
        return NULL;
    }
    // Playdate SDK gotcha: never invoke realloc(NULL, 0); `allocSize >= size >
    // 0` is guaranteed here.
    void *raw = fn(rctx->userCtx, NULL, allocSize);
    if (raw == NULL) {
        return NULL;
    }
    uintptr_t rawAddr = (uintptr_t)raw;
    uintptr_t aligned =
        (rawAddr + (effAlign - 1U)) & ~(uintptr_t)(effAlign - 1U);
    if (aligned < rawAddr || (size_t)(aligned - rawAddr) > allocSize - size) {
        (void)fn(rctx->userCtx, raw, 0U);
        return NULL;
    }
    memset((void *)aligned, 0, size);
    rctx->activeBytes += allocSize;
    if (rctx->activeBytes > rctx->peakBytes) {
        rctx->peakBytes = rctx->activeBytes;
    }
    rctx->activeAllocCount++;
    rctx->totalReserves++;
    if (outRawHandle != NULL)
        *outRawHandle = raw;
    if (outRawSize != NULL)
        *outRawSize = allocSize;
    return (void *)aligned;
}

static void helixReallocUnmap(void *ctx, void *alignedAddr, size_t size,
                              void *rawHandle, size_t rawSize) {
    (void)alignedAddr;
    (void)size;
    HelixBackingReallocCtx *rctx = (HelixBackingReallocCtx *)ctx;
    if (rctx == NULL || rawHandle == NULL) {
        return;
    }
    HelixReallocFn fn =
        (rctx->reallocFn != NULL) ? rctx->reallocFn : helixStdlibReallocAdapter;
    (void)fn(rctx->userCtx, rawHandle, 0U);
    if (rctx->activeBytes >= rawSize) {
        rctx->activeBytes -= rawSize;
    } else {
        rctx->activeBytes = 0U;
    }
    if (rctx->activeAllocCount > 0U) {
        rctx->activeAllocCount--;
    }
    rctx->totalUnmaps++;
}

bool HelixBackingStore_InitRealloc(HelixBackingStore *outStore,
                                   HelixBackingReallocCtx *rctx,
                                   HelixReallocFn reallocFn, void *userCtx,
                                   size_t maxBudgetBytes) {
    if (outStore == NULL || rctx == NULL) {
        return false;
    }
    memset(rctx, 0, sizeof(*rctx));
    rctx->reallocFn =
        (reallocFn != NULL) ? reallocFn : helixStdlibReallocAdapter;
    rctx->userCtx = userCtx;
    rctx->maxBudgetBytes = maxBudgetBytes;
    outStore->name = "no-mmu-realloc";
    outStore->supportsVirtualOvercommit = false;
    outStore->supportsPageRelease = false;
    outStore->returnsZeroedMemory = true;
    outStore->maxPhysicalBytes = maxBudgetBytes;
    outStore->reserve = helixReallocReserve;
    outStore->commit = helixNoMmuCommit;
    outStore->unmap = helixReallocUnmap;
    outStore->ctx = rctx;
    return true;
}

#if defined(SCALANATIVE_GC_HELIX_NO_MMU)
static HelixBackingReallocCtx helixDefaultNoMmuReallocCtx = {
    .reallocFn = helixStdlibReallocAdapter,
    .userCtx = NULL,
    .maxBudgetBytes = 0U,
    .activeBytes = 0U,
    .peakBytes = 0U,
    .activeAllocCount = 0U,
    .totalReserves = 0U,
    .totalUnmaps = 0U,
};

static const HelixBackingStore helixDefaultNoMmuStore = {
    .name = "no-mmu-realloc",
    .supportsVirtualOvercommit = false,
    .supportsPageRelease = false,
    .returnsZeroedMemory = true,
    .maxPhysicalBytes = 0U,
    .reserve = helixReallocReserve,
    .commit = helixNoMmuCommit,
    .unmap = helixReallocUnmap,
    .ctx = &helixDefaultNoMmuReallocCtx,
};
#endif

static _Atomic(const HelixBackingStore *) helixActiveBackingStore = NULL;

const HelixBackingStore *HelixBackingStore_DefaultOS(void) {
#if defined(SCALANATIVE_GC_HELIX_NO_MMU)
    return &helixDefaultNoMmuStore;
#else
    return &helixOsBackingStore;
#endif
}

#ifdef SCALANATIVE_HELIX_COMPRESSED_ZERO_BASE
size_t HelixBackingStore_FitHeap(const HelixBackingStore *store, size_t size,
                                 size_t alignment) {
    if (store == NULL || store->reserve != helixOsReserve) {
        return size;
    }
    const size_t smallest = (size_t)64U << 20;
    for (size_t fit = size; fit >= smallest; fit -= fit / 8U) {
        const size_t rounded = Helix_AlignUp(fit, alignment);
        void *mem = helixBsMapLowHeap(rounded, alignment);
        if (mem != NULL) {
            (void)munmap(mem, rounded);
            if (fit != size) {
                GC_LOG_WARN("Helix GC: maximum heap size lowered from %zu to "
                            "%zu MiB, the largest free range in the reach of "
                            "zero-based references",
                            size >> 20, fit >> 20);
            }
            return fit;
        }
    }
    return size;
}
#endif

void HelixBackingStore_SetDefault(const HelixBackingStore *store) {
    atomic_store_explicit(&helixActiveBackingStore, store,
                          memory_order_release);
}

const HelixBackingStore *HelixBackingStore_GetDefault(void) {
    const HelixBackingStore *store =
        atomic_load_explicit(&helixActiveBackingStore, memory_order_acquire);
    return (store != NULL) ? store : HelixBackingStore_DefaultOS();
}

size_t HelixBackingStore_RecommendedHeapBytesForArena(size_t arenaBytes,
                                                      size_t regionSize) {
    const size_t minReg = (size_t)1U << HELIX_MICRO_REGION_SHIFT;
    const size_t maxReg = (size_t)1U << HELIX_MAX_REGION_SHIFT;
    if (regionSize < minReg || regionSize > maxReg ||
        !helixIsPowerOfTwo(regionSize)) {
        return 0U;
    }
    // Reserve worst-case alignment slack (2 regions + 80 KiB metadata padding
    // including the ~45 KiB Green Tea span-ring pool inside the No-MMU arena)
    // plus ~18% metadata headroom (4 bitmaps <= 6.25% on 32-bit / 3.13% on
    // 64-bit, 6 card tables = 1.17%, CRDT = 0.78%, spanQueueState = 0.024%,
    // descriptors <= 0.39%, up to 32 groupRSets = 0.78% -> <= 9.5% actual).
    size_t slack = (regionSize * 2U) + ((size_t)80U << 10);
    if (arenaBytes <= slack) {
        return 0U;
    }
    size_t avail = arenaBytes - slack;
    // Exact overflow-free `avail * 100 / 118` across full 32/64-bit `size_t`.
    uint64_t avail64 = (uint64_t)avail;
    uint64_t heap64 =
        (avail64 / 118ULL) * 100ULL + ((avail64 % 118ULL) * 100ULL) / 118ULL;
    size_t heapBytes =
        (heap64 > (uint64_t)SIZE_MAX) ? SIZE_MAX : (size_t)heap64;
    heapBytes = (heapBytes / regionSize) * regionSize;
    if (heapBytes < regionSize * 4U) {
        return 0U;
    }
    return heapBytes;
}

#endif // defined(SCALANATIVE_GC_HELIX)

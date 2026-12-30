// =============================================================================
// Shared Off-Heap Direct Buffer PageStore & MaxDirectMemorySize Runtime
// =============================================================================
// Unified across all Scala Native GCs (Helix, Commix, Immix, Boehm, None).
//
// 3-Tier Cache-Line-Isolated, SIMD-Accelerated Off-Heap Architecture:
//   - Zero GC heap involvement and zero region pinning even with 100k+
//     suspended VirtualThread / epoll / kqueue / WSAPoll / io_uring buffers.
//   - Hardware-specific cache-line isolation (`DIRECT_CACHE_LINE_SIZE`: 128B on
//     Apple Silicon / POWER64, 256B on s390x, 32B on Cortex-M, 64B elsewhere)
//     across every hot global, striped statistics counter, segment bitmask, and
//     per-slice metadata entry to eliminate cross-core false sharing.
//   - Inlined SIMD zero-initialization (ARM64 NEON, x86_64 AVX2/SSE2) with
//     temporal stores for L1/L2-hot allocations and non-temporal streaming
//     stores for large reused spans, paired with OS-clean page zero-elision and
//     hardware freelist prefetching.
//
//   Tier 1 (Small <= 32 KiB on 64-bit, <= 8 KiB on 32-bit):
//     Per-OS-thread lock-free magazine allocator with 2-subclasses-per-octave
//     64B/128B-aligned size classes carved from page-aligned 64 KiB (16 KiB on
//     32-bit) slices (max internal fragmentation <= 33%). Same-thread alloc and
//     free execute zero atomics; cross-thread / Cleaner frees push to a
//     lock-free single-CAS `remoteFreeList` (ABA-free via owner whole-list
//     `exchange`). Full or thread-exited slices detach via a lock-free signed
//     `abandonedLive` protocol so the last freer immediately returns the slice
//     to its parent Segment with zero background scanning.
//
//   Tier 2 (Medium <= 2 MiB on 64-bit, <= 512 KiB on 32-bit):
//     4 MiB-aligned (1 MiB on 32-bit) Segments of 64 contiguous page-aligned
//     slices (slice 0 holds the Segment header; slices 1..63 are allocatable).
//     Hardware-bit-scan (`ctzll`/`popcountll`) SWAR claim/release on atomic
//     `freeMask` + `dirtyMask` elides zeroing on OS-clean pages (Linux
//     `MADV_DONTNEED`, Windows `MEM_DECOMMIT`) and supports lock-free coalesced
//     idle / quota-pressure OS page purging without holding locks across
//     syscalls.
//
//   Tier 3 (Huge > Tier 2 max or alignment > slice size):
//     Direct OS `mmap` / `VirtualAlloc` (with Linux `MADV_HUGEPAGE` hint on
//     >= 2 MiB when available) and immediate `munmap` / `VirtualFree` on free.

#if defined(__linux__) && !defined(_GNU_SOURCE)
#define _GNU_SOURCE
#endif

#include <errno.h>
#include <stdatomic.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#ifdef _WIN32
#define WIN32_LEAN_AND_MEAN
#include <windows.h>
#include <malloc.h>
#elif !defined(SCALANATIVE_GC_HELIX_NO_MMU)
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
#include <pthread.h>
#endif
#include <sys/mman.h>
#include <time.h>
#include <unistd.h>
#endif

#include "nativeMemory.h"
#include "shared/GCConfig.h"
#include "shared/GCTypes.h"
#include "shared/Parsing.h"
#include "shared/ScalaNativeGC.h"
#include "shared/Time.h"

#if defined(SCALANATIVE_MULTITHREADING_ENABLED) &&                             \
    !defined(SCALANATIVE_GC_HELIX_NO_MMU)
#include "shared/ThreadUtil.h"
#endif

// =============================================================================
// Hardware Cache-Line Isolation & Sanitizer / SIMD Feature Detection
// =============================================================================
#ifndef DIRECT_CACHE_LINE_SIZE
#if defined(__s390x__) || defined(__s390__)
#define DIRECT_CACHE_LINE_SIZE 256
#elif (defined(__APPLE__) && (defined(__aarch64__) || defined(__arm64__))) ||  \
    defined(__powerpc64__) || defined(__ppc64__) || defined(__PPC64__)
#define DIRECT_CACHE_LINE_SIZE 128
#elif defined(TARGET_PLAYDATE) || defined(__ARM_ARCH_7EM__) ||                 \
    defined(__ARM_ARCH_7M__) || defined(__ARM_ARCH_6M__) ||                    \
    defined(__ARM_ARCH_8M_BASE__) || defined(__ARM_ARCH_8M_MAIN__) ||          \
    defined(__ARM_ARCH_8_1M_MAIN__)
#define DIRECT_CACHE_LINE_SIZE 32
#else
#define DIRECT_CACHE_LINE_SIZE 64
#endif
#endif

_Static_assert(DIRECT_CACHE_LINE_SIZE >= 32 && DIRECT_CACHE_LINE_SIZE <= 256 &&
                   (DIRECT_CACHE_LINE_SIZE & (DIRECT_CACHE_LINE_SIZE - 1)) == 0,
               "DIRECT_CACHE_LINE_SIZE must be a power of two in [32, 256]");

#if defined(_MSC_VER)
#define SN_DIRECT_ALIGNAS(n) __declspec(align(n))
#define SN_DIRECT_PREFETCH_W(p) ((void)(p))
#else
#define SN_DIRECT_ALIGNAS(n) _Alignas(n)
#define SN_DIRECT_PREFETCH_W(p) __builtin_prefetch((p), 1, 3)
#endif

#if defined(__has_feature)
#if __has_feature(address_sanitizer)
#define SN_DIRECT_USE_SYSTEM_ALLOC 1
#define SN_DIRECT_NO_SIMD 1
#endif
#if __has_feature(thread_sanitizer) || __has_feature(memory_sanitizer) ||      \
    __has_feature(undefined_behavior_sanitizer)
#define SN_DIRECT_NO_SIMD 1
#endif
#endif
#if defined(__SANITIZE_ADDRESS__)
#define SN_DIRECT_USE_SYSTEM_ALLOC 1
#define SN_DIRECT_NO_SIMD 1
#endif
#if defined(__SANITIZE_THREAD__) || defined(__SANITIZE_MEMORY__) ||            \
    defined(__SANITIZE_UNDEFINED__) || defined(__CPROVER__)
#define SN_DIRECT_NO_SIMD 1
#endif
#if defined(SCALANATIVE_GC_HELIX_NO_MMU)
#define SN_DIRECT_USE_SYSTEM_ALLOC 1
#define SN_DIRECT_NO_SIMD 1
#endif

#if !defined(SN_DIRECT_NO_SIMD) &&                                             \
    ((defined(__aarch64__) && defined(__ARM_NEON)) || defined(_M_ARM64))
#define SN_DIRECT_SIMD_NEON 1
#include <arm_neon.h>
#elif !defined(SN_DIRECT_NO_SIMD) && defined(__AVX2__)
#define SN_DIRECT_SIMD_AVX2 1
#include <immintrin.h>
#elif !defined(SN_DIRECT_NO_SIMD) &&                                           \
    (defined(__SSE2__) || defined(_M_X64) || defined(_M_AMD64))
#define SN_DIRECT_SIMD_SSE2 1
#include <emmintrin.h>
#endif

#if defined(__clang__) && defined(__has_builtin)
#if __has_builtin(__builtin_nontemporal_store)
#define SN_DIRECT_HAS_NT_STORE 1
#endif
#endif

// Under LTO + multithreading + delimited continuations, prevent TLS addresses
// from being hoisted across suspension boundaries.
#if defined(SCALANATIVE_LTO_ENABLED) &&                                        \
    defined(SCALANATIVE_MULTITHREADING_ENABLED) &&                             \
    (defined(__SCALANATIVE_DELIMCC_ONESHOT) ||                                 \
     defined(__SCALANATIVE_DELIMCC_MULTISHOT))
#define SN_DIRECT_TLS_OUT_OF_LINE 1
#endif

// =============================================================================
// Striped Cache-Line-Isolated Direct Memory Statistics & Configuration
// =============================================================================
#define DIRECT_STATS_SHARDS 16U
#define DIRECT_STATS_SHARD_MASK (DIRECT_STATS_SHARDS - 1U)

typedef struct DirectStatsShard {
    SN_DIRECT_ALIGNAS(DIRECT_CACHE_LINE_SIZE) atomic_int_least64_t count;
    atomic_int_least64_t capacity;
    atomic_int_least64_t used;
} DirectStatsShard;

_Static_assert((sizeof(DirectStatsShard) % DIRECT_CACHE_LINE_SIZE) == 0U,
               "DirectStatsShard must occupy whole hardware cache lines");

static DirectStatsShard directStatsShards[DIRECT_STATS_SHARDS];

static SN_DIRECT_ALIGNAS(DIRECT_CACHE_LINE_SIZE)
    atomic_uint_least64_t directCommittedBytes = 0ULL;

static SN_DIRECT_ALIGNAS(DIRECT_CACHE_LINE_SIZE)
    atomic_size_t cachedDirectPageSize = 0U;

#if defined(SCALANATIVE_MULTITHREADING_ENABLED) &&                             \
    !defined(SCALANATIVE_GC_HELIX_NO_MMU)
static SN_DIRECT_ALIGNAS(DIRECT_CACHE_LINE_SIZE)
    atomic_uint_least32_t directNextStatsShard = 0U;

static SN_ThreadLocal uint32_t directTlsStatsShardPlusOne = 0U;

#ifdef SN_DIRECT_TLS_OUT_OF_LINE
static NOINLINE uint32_t directGetStatsShard(void) {
    uint32_t *volatile p = &directTlsStatsShardPlusOne;
    uint32_t cached = *p;
    if (UNLIKELY(cached == 0U)) {
        uint32_t assigned =
            (atomic_fetch_add_explicit(&directNextStatsShard, 1U,
                                       memory_order_relaxed) &
             DIRECT_STATS_SHARD_MASK) +
            1U;
        *p = assigned;
        return assigned - 1U;
    }
    return cached - 1U;
}
#else
static inline uint32_t directGetStatsShard(void) {
    uint32_t cached = directTlsStatsShardPlusOne;
    if (UNLIKELY(cached == 0U)) {
        uint32_t assigned =
            (atomic_fetch_add_explicit(&directNextStatsShard, 1U,
                                       memory_order_relaxed) &
             DIRECT_STATS_SHARD_MASK) +
            1U;
        directTlsStatsShardPlusOne = assigned;
        return assigned - 1U;
    }
    return cached - 1U;
}
#endif
#else
static inline uint32_t directGetStatsShard(void) { return 0U; }
#endif

static bool directEnvEqualsUnlimited(const char *s) {
    if (s == NULL) {
        return false;
    }
    while (*s == ' ' || *s == '\t') {
        s++;
    }
    const char *target = "unlimited";
    for (size_t i = 0U; target[i] != '\0'; i++) {
        char c = s[i];
        if (c >= 'A' && c <= 'Z') {
            c = (char)(c - 'A' + 'a');
        }
        if (c != target[i]) {
            return false;
        }
    }
    s += 9;
    while (*s == ' ' || *s == '\t') {
        s++;
    }
    return *s == '\0';
}

size_t scalanative_GC_get_max_direct_memory_size(void) {
    const char *rawEnv = getenv("GC_MAX_DIRECT_MEMORY_SIZE");
    if (rawEnv != NULL) {
        if (directEnvEqualsUnlimited(rawEnv)) {
            return SIZE_MAX;
        }
        if (Parse_Env_Is_Size("GC_MAX_DIRECT_MEMORY_SIZE")) {
            size_t envLimit =
                Parse_Env_Or_Default("GC_MAX_DIRECT_MEMORY_SIZE", 0U);
            if (envLimit > 0U) {
                return envLimit;
            }
        }
    }
#ifdef SCALANATIVE_GC_CONFIG_MAX_DIRECT_MEMORY_SIZE
    {
        uint64_t rawCfg =
            (uint64_t)SCALANATIVE_GC_CONFIG_MAX_DIRECT_MEMORY_SIZE;
        if (rawCfg > 0ULL) {
#if SIZE_MAX < UINT64_MAX
            return (rawCfg > (uint64_t)SIZE_MAX) ? SIZE_MAX : (size_t)rawCfg;
#else
            return (size_t)rawCfg;
#endif
        }
    }
#endif
    return scalanative_GC_get_max_heapsize();
}

size_t scalanative_direct_memory_page_size(void) {
    size_t cached =
        atomic_load_explicit(&cachedDirectPageSize, memory_order_relaxed);
    if (LIKELY(cached != 0U)) {
        return cached;
    }
    size_t pageSize = 4096U;
#if defined(_WIN32)
    SYSTEM_INFO si;
    GetSystemInfo(&si);
    if (si.dwPageSize >= 4096U &&
        (si.dwPageSize & (si.dwPageSize - 1U)) == 0U) {
        pageSize = (size_t)si.dwPageSize;
    }
#elif !defined(SCALANATIVE_GC_HELIX_NO_MMU)
    long sc = sysconf(_SC_PAGESIZE);
    if (sc >= 4096L) {
        size_t ps = (size_t)sc;
        if ((ps & (ps - 1U)) == 0U) {
            pageSize = ps;
        }
    }
#endif
    atomic_store_explicit(&cachedDirectPageSize, pageSize,
                          memory_order_relaxed);
    return pageSize;
}

void scalanative_direct_memory_stats_add(int64_t countDelta,
                                         int64_t capacityDelta,
                                         int64_t usedDelta) {
    DirectStatsShard *shard = &directStatsShards[directGetStatsShard()];
    if (countDelta != 0) {
        atomic_fetch_add_explicit(&shard->count, countDelta,
                                  memory_order_relaxed);
    }
    if (capacityDelta != 0) {
        atomic_fetch_add_explicit(&shard->capacity, capacityDelta,
                                  memory_order_relaxed);
    }
    if (usedDelta != 0) {
        atomic_fetch_add_explicit(&shard->used, usedDelta,
                                  memory_order_relaxed);
    }
}

uint64_t scalanative_direct_memory_committed_bytes(void) {
    return atomic_load_explicit(&directCommittedBytes, memory_order_relaxed);
}

void scalanative_direct_memory_stats(int64_t *stats) {
    if (stats == NULL) {
        return;
    }
    int64_t count = 0;
    int64_t cap = 0;
    int64_t usedTracked = 0;
    for (uint32_t i = 0U; i < DIRECT_STATS_SHARDS; i++) {
        count += atomic_load_explicit(&directStatsShards[i].count,
                                      memory_order_relaxed);
        cap += atomic_load_explicit(&directStatsShards[i].capacity,
                                    memory_order_relaxed);
        usedTracked += atomic_load_explicit(&directStatsShards[i].used,
                                            memory_order_relaxed);
    }
    uint64_t committed =
        atomic_load_explicit(&directCommittedBytes, memory_order_relaxed);
    if (count < 0)
        count = 0;
    if (cap < 0)
        cap = 0;
    if (usedTracked < 0)
        usedTracked = 0;
    int64_t used = usedTracked;
    if (committed > 0ULL && (uint64_t)used < committed &&
        committed <= (uint64_t)INT64_MAX) {
        used = (int64_t)committed;
    }
    stats[0] = count;
    stats[1] = cap;
    stats[2] = used;
}

#if defined(SN_DIRECT_USE_SYSTEM_ALLOC)
// Under ASan (full redzone/UAF instrumentation) or NO_MMU embedded targets,
// delegate directly to the platform allocator (zero pthread/mmap symbols).

#if !defined(SCALANATIVE_GC_HELIX_NO_MMU)
static inline bool directMemIsValidAlignment(size_t alignment) {
    return alignment > sizeof(void *) && (alignment & (alignment - 1U)) == 0U;
}
#endif

void *scalanative_direct_memory_alloc_aligned(size_t size, size_t alignment) {
    if (size == 0U) {
        return NULL;
    }
#if defined(SCALANATIVE_GC_HELIX_NO_MMU)
    (void)alignment;
    return calloc(1U, size);
#elif defined(_WIN32)
    if (directMemIsValidAlignment(alignment)) {
        void *ptr = _aligned_malloc(size, alignment);
        if (ptr != NULL) {
            memset(ptr, 0, size);
        }
        return ptr;
    }
    return calloc(1U, size);
#else
    if (directMemIsValidAlignment(alignment)) {
        void *ptr = NULL;
        if (posix_memalign(&ptr, alignment, size) != 0 || ptr == NULL) {
            return NULL;
        }
        memset(ptr, 0, size);
        return ptr;
    }
    return calloc(1U, size);
#endif
}

void scalanative_direct_memory_free_aligned(void *ptr, size_t size,
                                            size_t alignment) {
    (void)size;
    if (ptr == NULL) {
        return;
    }
#if defined(_WIN32) && !defined(SCALANATIVE_GC_HELIX_NO_MMU)
    if (directMemIsValidAlignment(alignment)) {
        _aligned_free(ptr);
        return;
    }
#else
    (void)alignment;
#endif
    free(ptr);
}

uint64_t scalanative_direct_memory_purge_idle(bool forceAll) {
    (void)forceAll;
    return 0ULL;
}

#else // Production MMU DirectPageStore (Linux / macOS / BSD / Windows)

// =============================================================================
// Hardware SIMD Zero-Initialization (Temporal L1/L2 Hot + Non-Temporal Large)
// =============================================================================
#define DIRECT_NT_ZERO_THRESHOLD ((size_t)256U << 10) // 256 KiB

// Zero `alignedLen` bytes starting at 64-byte-aligned `dst` (`alignedLen` is a
// positive multiple of 64). Uses temporal vector stores for L1/L2-hot sizes
// (`<= 256 KiB`) so freshly allocated buffers stay cache-hot for immediate I/O
// writes, and non-temporal streaming stores above 256 KiB to avoid evicting
// hot application working sets from L2/L3.
static inline void directSimdZeroAligned64(void *dst, size_t alignedLen) {
    if (UNLIKELY(alignedLen == 0U)) {
        return;
    }
#if defined(SN_DIRECT_SIMD_AVX2)
    uint8_t *p = (uint8_t *)dst;
    const __m256i z = _mm256_setzero_si256();
    if (LIKELY(alignedLen <= DIRECT_NT_ZERO_THRESHOLD)) {
        for (size_t off = 0U; off < alignedLen; off += 64U) {
            _mm256_store_si256((__m256i *)(p + off + 0U), z);
            _mm256_store_si256((__m256i *)(p + off + 32U), z);
        }
    } else {
        for (size_t off = 0U; off < alignedLen; off += 64U) {
            _mm256_stream_si256((__m256i *)(p + off + 0U), z);
            _mm256_stream_si256((__m256i *)(p + off + 32U), z);
        }
        _mm_sfence();
    }
#elif defined(SN_DIRECT_SIMD_SSE2)
    uint8_t *p = (uint8_t *)dst;
    const __m128i z = _mm_setzero_si128();
    if (LIKELY(alignedLen <= DIRECT_NT_ZERO_THRESHOLD)) {
        for (size_t off = 0U; off < alignedLen; off += 64U) {
            _mm_store_si128((__m128i *)(p + off + 0U), z);
            _mm_store_si128((__m128i *)(p + off + 16U), z);
            _mm_store_si128((__m128i *)(p + off + 32U), z);
            _mm_store_si128((__m128i *)(p + off + 48U), z);
        }
    } else {
        for (size_t off = 0U; off < alignedLen; off += 64U) {
            _mm_stream_si128((__m128i *)(p + off + 0U), z);
            _mm_stream_si128((__m128i *)(p + off + 16U), z);
            _mm_stream_si128((__m128i *)(p + off + 32U), z);
            _mm_stream_si128((__m128i *)(p + off + 48U), z);
        }
        _mm_sfence();
    }
#elif defined(SN_DIRECT_SIMD_NEON)
    uint8_t *p = (uint8_t *)dst;
    if (LIKELY(alignedLen <= DIRECT_NT_ZERO_THRESHOLD)) {
        const uint8x16_t z = vdupq_n_u8(0U);
        for (size_t off = 0U; off < alignedLen; off += 64U) {
            vst1q_u8(p + off + 0U, z);
            vst1q_u8(p + off + 16U, z);
            vst1q_u8(p + off + 32U, z);
            vst1q_u8(p + off + 48U, z);
        }
    } else {
#if defined(SN_DIRECT_HAS_NT_STORE)
        typedef uint64_t direct_nt_u64x4
            __attribute__((vector_size(32), aligned(16), __may_alias__));
        const direct_nt_u64x4 z = {0ULL, 0ULL, 0ULL, 0ULL};
        for (size_t off = 0U; off < alignedLen; off += 64U) {
            __builtin_nontemporal_store(
                z, (direct_nt_u64x4 *)(void *)(p + off + 0U));
            __builtin_nontemporal_store(
                z, (direct_nt_u64x4 *)(void *)(p + off + 32U));
        }
        atomic_thread_fence(memory_order_release);
#elif defined(__GNUC__) && defined(__aarch64__)
        const uint8x16_t z = vdupq_n_u8(0U);
        for (size_t off = 0U; off < alignedLen; off += 64U) {
            uint8_t *q = p + off;
            __asm__ volatile("stnp %q0, %q0, [%1]\n\t"
                             "stnp %q0, %q0, [%1, #32]"
                             :
                             : "w"(z), "r"(q)
                             : "memory");
        }
        atomic_thread_fence(memory_order_release);
#else
        const uint8x16_t z = vdupq_n_u8(0U);
        for (size_t off = 0U; off < alignedLen; off += 64U) {
            vst1q_u8(p + off + 0U, z);
            vst1q_u8(p + off + 16U, z);
            vst1q_u8(p + off + 32U, z);
            vst1q_u8(p + off + 48U, z);
        }
#endif
    }
#else
    memset(dst, 0, alignedLen);
#endif
}

#if UINTPTR_MAX > UINT32_MAX
#define DIRECT_SLICE_SHIFT 16U // 64 KiB page-aligned slices (4K & 16K pages)
// 17 size classes (2 per octave above 256B, all >= 128B are 128B-aligned):
// 64, 128, 256, 384, 512, 768, 1K, 1.5K, 2K, 3K, 4K, 6K, 8K, 12K, 16K, 24K, 32K
#define DIRECT_SMALL_CLASSES 17U
#define DIRECT_SLICE_META_ALIGN                                                \
    ((DIRECT_CACHE_LINE_SIZE > 64) ? DIRECT_CACHE_LINE_SIZE : 64)
#else
#define DIRECT_SLICE_SHIFT 14U // 16 KiB page-aligned slices on 32-bit
// 13 size classes: 64, 128, 256, 384, 512, 768, 1K, 1.5K, 2K, 3K, 4K, 6K, 8K
#define DIRECT_SMALL_CLASSES 13U
#define DIRECT_SLICE_META_ALIGN                                                \
    ((DIRECT_CACHE_LINE_SIZE > 128)                                            \
         ? 128                                                                 \
         : ((DIRECT_CACHE_LINE_SIZE > 64) ? DIRECT_CACHE_LINE_SIZE : 64))
#endif

#define DIRECT_SLICE_SIZE ((size_t)1U << DIRECT_SLICE_SHIFT)
#define DIRECT_SLICES_PER_SEG 64U
#define DIRECT_SEGMENT_SHIFT (DIRECT_SLICE_SHIFT + 6U)
#define DIRECT_SEGMENT_SIZE ((size_t)1U << DIRECT_SEGMENT_SHIFT)
#define DIRECT_SEGMENT_MASK (~(uintptr_t)(DIRECT_SEGMENT_SIZE - 1U))
#define DIRECT_USABLE_MASK (~1ULL) // Slice 0 holds DirectSegment header

#define DIRECT_SMALL_MAX_SHIFT (DIRECT_SLICE_SHIFT - 1U)
#define DIRECT_SMALL_MAX_BYTES ((size_t)1U << DIRECT_SMALL_MAX_SHIFT)
#define DIRECT_MEDIUM_MAX_SLICES 32U
#define DIRECT_MEDIUM_MAX_BYTES                                                \
    ((size_t)DIRECT_MEDIUM_MAX_SLICES << DIRECT_SLICE_SHIFT)

#define DIRECT_IDLE_PURGE_NS ((uint64_t)4000000000ULL) // 4 seconds
#define DIRECT_REMOTE_ABANDONED ((void *)(uintptr_t)1U)

// Per-slice small-object magazine metadata, isolated to full hardware cache
// lines inside slice 0 of `DirectSegment` so concurrent threads owning adjacent
// slices experience zero false sharing. On 128B+ cache-line CPUs, remote-free
// atomics sit in the first 64B sub-sector and owner-local fields sit in the
// second 64B sub-sector.
typedef struct DirectSmallSlice {
    SN_DIRECT_ALIGNAS(DIRECT_SLICE_META_ALIGN) _Atomic(void *) remoteFreeList;
    _Atomic(int32_t) abandonedLive;
    _Atomic(uint32_t) ownerTag; // 0 = medium/free, >0 = small-slice class+1
#if DIRECT_SLICE_META_ALIGN >= 128
    uint8_t remotePad[64 - sizeof(_Atomic(void *)) - sizeof(_Atomic(int32_t)) -
                      sizeof(_Atomic(uint32_t))];
#endif
    void *localFreeList;
    uint32_t localAllocCount;
    uint16_t bumpedCount;
    uint16_t capacitySlots;
    uint8_t sizeClass;
    uint8_t sliceClean;
} DirectSmallSlice;

_Static_assert((sizeof(DirectSmallSlice) % DIRECT_SLICE_META_ALIGN) == 0U,
               "DirectSmallSlice must be hardware cache-line aligned");

typedef struct DirectSegment {
    // Cache line 0: read-mostly topology fields (written once at map time).
    SN_DIRECT_ALIGNAS(DIRECT_CACHE_LINE_SIZE) struct DirectSegment *next;
#ifdef _WIN32
    void *rawReservation;
#endif
    // Cache line 1: atomic slice allocation / OS-commit / zero-elision masks.
    SN_DIRECT_ALIGNAS(DIRECT_CACHE_LINE_SIZE) _Atomic(uint64_t) freeMask;
    _Atomic(uint64_t) committedMask;
    _Atomic(uint64_t) dirtyMask;
    // Per-slice release timestamps for coalesced idle purging.
    SN_DIRECT_ALIGNAS(DIRECT_CACHE_LINE_SIZE)
    _Atomic(uint64_t) freedAtNs[DIRECT_SLICES_PER_SEG];
    // Per-slice cache-line-isolated magazine metadata.
    DirectSmallSlice slices[DIRECT_SLICES_PER_SEG];
} DirectSegment;

_Static_assert(sizeof(DirectSegment) <= DIRECT_SLICE_SIZE,
               "DirectSegment header must fit inside slice 0");

typedef struct DirectThreadCache {
    SN_DIRECT_ALIGNAS(DIRECT_CACHE_LINE_SIZE)
    DirectSegment *activeSeg[DIRECT_SMALL_CLASSES];
    uint32_t activeSliceIdx[DIRECT_SMALL_CLASSES];
} DirectThreadCache;

static SN_DIRECT_ALIGNAS(DIRECT_CACHE_LINE_SIZE) _Atomic(DirectSegment *)
    directSegListHead = NULL;

static SN_DIRECT_ALIGNAS(DIRECT_CACHE_LINE_SIZE) _Atomic(uint32_t)
    directReleaseTick = 0U;

static SN_DIRECT_ALIGNAS(DIRECT_CACHE_LINE_SIZE) _Atomic(uint64_t)
    directLastAutoPurgeNs = 0ULL;

static inline uint64_t directNowNs(void) {
    return (uint64_t)Time_current_nanos();
}

// Branchless hardware bit-scan size-class mapping (2 subclasses per octave
// above 256B; every class >= 128B is a multiple of 128B, max waste <= 33%):
//   0: 64, 1: 128, 2: 256, 3: 384, 4: 512, 5: 768, 6: 1024, 7: 1536, ...
static inline uint32_t directSmallClassForSize(size_t effSize) {
    if (effSize <= 64U) {
        return 0U;
    }
    if (effSize <= 128U) {
        return 1U;
    }
    if (effSize <= 256U) {
        return 2U;
    }
    size_t v = effSize - 1U;
#if UINTPTR_MAX > UINT32_MAX
    unsigned msb = 63U - (unsigned)__builtin_clzll((unsigned long long)v);
#else
    unsigned msb = 31U - (unsigned)__builtin_clz((unsigned int)v);
#endif
    unsigned half = (unsigned)((v >> (msb - 1U)) & 1U);
    return 3U + ((msb - 8U) << 1) + half;
}

static inline size_t directSlotSizeForClass(uint32_t cls) {
    if (cls <= 2U) {
        return (size_t)64U << cls;
    }
    uint32_t m = cls - 3U;
    uint32_t odd = m & 1U;
    return ((size_t)(3U - odd) << (7U + (m >> 1) + odd));
}

static inline void directAccountCommittedAdd(uint64_t bytes) {
    if (bytes > 0ULL) {
        atomic_fetch_add_explicit(&directCommittedBytes, bytes,
                                  memory_order_relaxed);
    }
}

static inline void directAccountCommittedSub(uint64_t bytes) {
    if (bytes == 0ULL) {
        return;
    }
    uint64_t cur =
        atomic_load_explicit(&directCommittedBytes, memory_order_relaxed);
    while (cur > 0ULL) {
        uint64_t next = (cur <= bytes) ? 0ULL : (cur - bytes);
        if (atomic_compare_exchange_weak_explicit(&directCommittedBytes, &cur,
                                                  next, memory_order_relaxed,
                                                  memory_order_relaxed)) {
            return;
        }
    }
}

// Allocate a strictly `DIRECT_SEGMENT_SIZE`-aligned virtual segment and
// pre-claim slices `[1, 1 + initialCount)` BEFORE publishing onto
// `directSegListHead` so concurrent allocators cannot steal the caller's span
// and trigger spurious OOM.
static DirectSegment *directMapNewSegment(uint32_t initialCount,
                                          uint32_t *outStart,
                                          bool *outAllClean) {
    if (UNLIKELY(initialCount == 0U || initialCount >= DIRECT_SLICES_PER_SEG)) {
        return NULL;
    }
    const size_t segSz = DIRECT_SEGMENT_SIZE;
    const uint64_t want = ((1ULL << initialCount) - 1ULL) << 1;
#ifdef _WIN32
    void *raw = VirtualAlloc(NULL, segSz * 2U, MEM_RESERVE, PAGE_NOACCESS);
    if (raw == NULL) {
        return NULL;
    }
    uintptr_t rawAddr = (uintptr_t)raw;
    uintptr_t alignedAddr = (rawAddr + segSz - 1U) & DIRECT_SEGMENT_MASK;
    // Commit slice 0 (metadata) plus the caller's pre-claimed span `[1..1+N)`.
    if (VirtualAlloc((void *)alignedAddr,
                     (size_t)(1U + initialCount) << DIRECT_SLICE_SHIFT,
                     MEM_COMMIT, PAGE_READWRITE) == NULL) {
        VirtualFree(raw, 0U, MEM_RELEASE);
        return NULL;
    }
    DirectSegment *seg = (DirectSegment *)alignedAddr;
    seg->rawReservation = raw;
#else
    void *raw = mmap(NULL, segSz * 2U, PROT_READ | PROT_WRITE,
                     MAP_PRIVATE | MAP_ANON, -1, 0);
    if (raw == MAP_FAILED) {
        return NULL;
    }
    uintptr_t rawAddr = (uintptr_t)raw;
    uintptr_t alignedAddr = (rawAddr + segSz - 1U) & DIRECT_SEGMENT_MASK;
    size_t lead = (size_t)(alignedAddr - rawAddr);
    size_t trail = segSz - lead;
    if (lead > 0U) {
        munmap(raw, lead);
    }
    if (trail > 0U) {
        munmap((void *)(alignedAddr + segSz), trail);
    }
    DirectSegment *seg = (DirectSegment *)alignedAddr;
#endif
    seg->next = NULL;
    atomic_init(&seg->freeMask, DIRECT_USABLE_MASK & ~want);
    atomic_init(&seg->committedMask, want);
    atomic_init(&seg->dirtyMask, 0ULL);
    for (uint32_t i = 0U; i < DIRECT_SLICES_PER_SEG; i++) {
        atomic_init(&seg->freedAtNs[i], 0ULL);
        atomic_init(&seg->slices[i].remoteFreeList, NULL);
        atomic_init(&seg->slices[i].abandonedLive, 0);
        atomic_init(&seg->slices[i].ownerTag, 0U);
    }
    directAccountCommittedAdd((uint64_t)initialCount << DIRECT_SLICE_SHIFT);
    DirectSegment *head =
        atomic_load_explicit(&directSegListHead, memory_order_acquire);
    do {
        seg->next = head;
    } while (!atomic_compare_exchange_weak_explicit(&directSegListHead, &head,
                                                    seg, memory_order_release,
                                                    memory_order_acquire));
    *outStart = 1U;
    *outAllClean = true;
    return seg;
}

static bool directCommitSliceRange(DirectSegment *seg, uint32_t startIdx,
                                   uint32_t count, uint64_t spanMask) {
    uint64_t prevComm =
        atomic_load_explicit(&seg->committedMask, memory_order_relaxed);
    uint64_t needComm = spanMask & ~prevComm;
    if (needComm == 0ULL) {
        return true;
    }
#ifdef _WIN32
    void *addr =
        (void *)((uintptr_t)seg + ((size_t)startIdx << DIRECT_SLICE_SHIFT));
    size_t len = (size_t)count << DIRECT_SLICE_SHIFT;
    if (VirtualAlloc(addr, len, MEM_COMMIT, PAGE_READWRITE) == NULL) {
        return false;
    }
#else
    (void)startIdx;
    (void)count;
#endif
    uint64_t newlyCommitted =
        ~atomic_fetch_or_explicit(&seg->committedMask, needComm,
                                  memory_order_acq_rel) &
        needComm;
    uint32_t newSlices = (uint32_t)__builtin_popcountll(newlyCommitted);
    directAccountCommittedAdd((uint64_t)newSlices << DIRECT_SLICE_SHIFT);
    return true;
}

// Hardware bit-scan (`ctzll`) SWAR search for `count` contiguous 1-bits in
// `freeMask` (bits 1..63). Returns starting slice index in `1..63`, or `0`.
static inline uint32_t directFindContiguousFree(uint64_t freeMask,
                                                uint32_t count) {
    if (LIKELY(count == 1U)) {
        uint64_t usable = freeMask & DIRECT_USABLE_MASK;
        return usable != 0ULL ? (uint32_t)__builtin_ctzll(usable) : 0U;
    }
    uint64_t runMask = ((1ULL << count) - 1ULL);
    uint64_t avail = freeMask & DIRECT_USABLE_MASK;
    while (avail != 0ULL) {
        uint32_t pos = (uint32_t)__builtin_ctzll(avail);
        if (pos + count > DIRECT_SLICES_PER_SEG) {
            return 0U;
        }
        uint64_t want = runMask << pos;
        if ((avail & want) == want) {
            return pos;
        }
        uint64_t inv = (~avail) >> pos;
        uint32_t skip = inv != 0ULL ? (uint32_t)__builtin_ctzll(inv) : count;
        if (skip == 0U) {
            skip = 1U;
        }
        uint32_t nextPos = pos + skip;
        if (nextPos >= DIRECT_SLICES_PER_SEG) {
            return 0U;
        }
        avail &= (~0ULL << nextPos);
    }
    return 0U;
}

static bool directTryClaimSpanInSeg(DirectSegment *seg, uint32_t count,
                                    uint32_t *outStart, bool *outAllClean) {
    uint64_t cur = atomic_load_explicit(&seg->freeMask, memory_order_acquire);
    for (;;) {
        uint32_t pos = directFindContiguousFree(cur, count);
        if (pos == 0U) {
            return false;
        }
        uint64_t want = ((count == 64U) ? ~0ULL : ((1ULL << count) - 1ULL))
                        << pos;
        if (atomic_compare_exchange_weak_explicit(
                &seg->freeMask, &cur, cur & ~want, memory_order_acq_rel,
                memory_order_acquire)) {
            if (!directCommitSliceRange(seg, pos, count, want)) {
                atomic_fetch_or_explicit(&seg->freeMask, want,
                                         memory_order_release);
                return false;
            }
            uint64_t dirty =
                atomic_load_explicit(&seg->dirtyMask, memory_order_relaxed) &
                want;
            *outStart = pos;
            *outAllClean = (dirty == 0ULL);
            return true;
        }
    }
}

static DirectSegment *directClaimSpan(uint32_t count, uint32_t *outStart,
                                      bool *outAllClean) {
    for (DirectSegment *seg =
             atomic_load_explicit(&directSegListHead, memory_order_acquire);
         seg != NULL; seg = seg->next) {
        if (directTryClaimSpanInSeg(seg, count, outStart, outAllClean)) {
            return seg;
        }
    }
    return directMapNewSegment(count, outStart, outAllClean);
}

static void directMaybeAutoPurge(uint64_t nowNs) {
    uint32_t tick =
        atomic_fetch_add_explicit(&directReleaseTick, 1U, memory_order_relaxed);
    if (LIKELY((tick & 63U) != 63U)) {
        return;
    }
    uint64_t prevNs =
        atomic_load_explicit(&directLastAutoPurgeNs, memory_order_relaxed);
    if (nowNs > prevNs && (nowNs - prevNs) >= DIRECT_IDLE_PURGE_NS &&
        atomic_compare_exchange_strong_explicit(&directLastAutoPurgeNs, &prevNs,
                                                nowNs, memory_order_acq_rel,
                                                memory_order_relaxed)) {
        (void)scalanative_direct_memory_purge_idle(false);
    }
}

static void directReleaseSpan(DirectSegment *seg, uint32_t startIdx,
                              uint32_t count) {
    uint64_t nowNs = directNowNs();
    uint64_t spanMask = ((count == 64U) ? ~0ULL : ((1ULL << count) - 1ULL))
                        << startIdx;
    for (uint32_t k = 0U; k < count; k++) {
        DirectSmallSlice *sl = &seg->slices[startIdx + k];
        atomic_store_explicit(&sl->ownerTag, 0U, memory_order_relaxed);
        atomic_store_explicit(&sl->remoteFreeList, NULL, memory_order_relaxed);
        atomic_store_explicit(&sl->abandonedLive, 0, memory_order_relaxed);
        atomic_store_explicit(&seg->freedAtNs[startIdx + k], nowNs,
                              memory_order_relaxed);
    }
    atomic_fetch_or_explicit(&seg->dirtyMask, spanMask, memory_order_relaxed);
    atomic_fetch_or_explicit(&seg->freeMask, spanMask, memory_order_release);
    directMaybeAutoPurge(nowNs);
}

// =============================================================================
// Tier 1: Per-OS-Thread Lock-Free Small-Buffer Magazine (Zero-Atomic Fast Path)
// =============================================================================
static void directDetachSmallSlice(DirectSegment *seg, uint32_t sliceIdx) {
    DirectSmallSlice *sl = &seg->slices[sliceIdx];
    // Harvest all pending remote frees before publishing REMOTE_ABANDONED.
    void *remote = atomic_exchange_explicit(
        &sl->remoteFreeList, DIRECT_REMOTE_ABANDONED, memory_order_acq_rel);
    uint32_t harvested = 0U;
    while (remote != NULL && remote != DIRECT_REMOTE_ABANDONED) {
        void *next = *(void **)remote;
        harvested++;
        remote = next;
    }
    uint32_t remaining = (sl->localAllocCount > harvested)
                             ? (sl->localAllocCount - harvested)
                             : 0U;
    sl->localFreeList = NULL;
    sl->localAllocCount = 0U;
    if (remaining == 0U) {
        directReleaseSpan(seg, sliceIdx, 1U);
        return;
    }
    // Lock-free signed handoff: any remote freer observing REMOTE_ABANDONED
    // BEFORE this `fetch_add(+remaining)` decremented `abandonedLive` into
    // negative territory (never observing 1 -> 0). If `prev + remaining == 0`,
    // all remaining slots were already freed concurrently -> release now;
    // otherwise the final remote freer observing `prev == 1` (1 -> 0) releases.
    int32_t prev = atomic_fetch_add_explicit(
        &sl->abandonedLive, (int32_t)remaining, memory_order_acq_rel);
    if (prev + (int32_t)remaining == 0) {
        directReleaseSpan(seg, sliceIdx, 1U);
    }
}

#ifndef SCALANATIVE_MULTITHREADING_ENABLED
// Single-threaded builds: zero pthread / FLS dependencies, 1-instruction cache
// access.
static SN_DIRECT_ALIGNAS(DIRECT_CACHE_LINE_SIZE)
    DirectThreadCache stDirectCache;

static inline DirectThreadCache *directGetThreadCache(bool create) {
    (void)create;
    return &stDirectCache;
}
#else
static SN_ThreadLocal DirectThreadCache *directTlsCache = NULL;

static void directFreeThreadCacheMem(DirectThreadCache *tc) {
#ifdef _WIN32
    _aligned_free(tc);
#else
    free(tc);
#endif
}

static DirectThreadCache *directAllocThreadCacheMem(void) {
    DirectThreadCache *tc = NULL;
#ifdef _WIN32
    tc = (DirectThreadCache *)_aligned_malloc(sizeof(DirectThreadCache),
                                              DIRECT_CACHE_LINE_SIZE);
    if (tc != NULL) {
        memset(tc, 0, sizeof(DirectThreadCache));
    }
#else
    if (posix_memalign((void **)&tc, DIRECT_CACHE_LINE_SIZE,
                       sizeof(DirectThreadCache)) == 0 &&
        tc != NULL) {
        memset(tc, 0, sizeof(DirectThreadCache));
    } else {
        tc = NULL;
    }
#endif
    return tc;
}

static void directDestroyThreadCache(void *raw) {
    DirectThreadCache *tc = (DirectThreadCache *)raw;
    if (tc == NULL) {
        return;
    }
    directTlsCache = NULL;
    for (uint32_t cls = 0U; cls < DIRECT_SMALL_CLASSES; cls++) {
        if (tc->activeSeg[cls] != NULL) {
            directDetachSmallSlice(tc->activeSeg[cls], tc->activeSliceIdx[cls]);
            tc->activeSeg[cls] = NULL;
            tc->activeSliceIdx[cls] = 0U;
        }
    }
    directFreeThreadCacheMem(tc);
}

#ifdef _WIN32
static INIT_ONCE directCacheKeyOnce = INIT_ONCE_STATIC_INIT;
static DWORD directCacheFlsKey = FLS_OUT_OF_INDEXES;

static void CALLBACK directWinFlsCleanup(void *val) {
    directDestroyThreadCache(val);
}

static BOOL CALLBACK directInitFlsKey(PINIT_ONCE once, PVOID arg,
                                      PVOID *context) {
    (void)once;
    (void)arg;
    (void)context;
    directCacheFlsKey = FlsAlloc(directWinFlsCleanup);
    return directCacheFlsKey != FLS_OUT_OF_INDEXES;
}

static NOINLINE DirectThreadCache *directCreateThreadCacheSlow(void) {
    if (!InitOnceExecuteOnce(&directCacheKeyOnce, directInitFlsKey, NULL,
                             NULL)) {
        return NULL;
    }
    DirectThreadCache *tc = (DirectThreadCache *)FlsGetValue(directCacheFlsKey);
    if (tc == NULL) {
        tc = directAllocThreadCacheMem();
        if (tc == NULL) {
            return NULL;
        }
        if (!FlsSetValue(directCacheFlsKey, tc)) {
            directFreeThreadCacheMem(tc);
            return NULL;
        }
    }
    directTlsCache = tc;
    return tc;
}
#else
static pthread_once_t directCacheKeyOnce = PTHREAD_ONCE_INIT;
static pthread_key_t directCacheTlsKey;
static bool directCacheKeyReady = false;

static void directInitTlsKey(void) {
    if (pthread_key_create(&directCacheTlsKey, directDestroyThreadCache) == 0) {
        directCacheKeyReady = true;
    }
}

static NOINLINE DirectThreadCache *directCreateThreadCacheSlow(void) {
    pthread_once(&directCacheKeyOnce, directInitTlsKey);
    if (!directCacheKeyReady) {
        return NULL;
    }
    DirectThreadCache *tc =
        (DirectThreadCache *)pthread_getspecific(directCacheTlsKey);
    if (tc == NULL) {
        tc = directAllocThreadCacheMem();
        if (tc == NULL) {
            return NULL;
        }
        if (pthread_setspecific(directCacheTlsKey, tc) != 0) {
            directFreeThreadCacheMem(tc);
            return NULL;
        }
    }
    directTlsCache = tc;
    return tc;
}
#endif

#ifdef SN_DIRECT_TLS_OUT_OF_LINE
static NOINLINE DirectThreadCache *directGetThreadCache(bool create) {
    DirectThreadCache **volatile p = &directTlsCache;
    DirectThreadCache *tc = *p;
    if (UNLIKELY(tc == NULL && create)) {
        return directCreateThreadCacheSlow();
    }
    return tc;
}
#else
static inline DirectThreadCache *directGetThreadCache(bool create) {
    DirectThreadCache *tc = directTlsCache;
    if (UNLIKELY(tc == NULL && create)) {
        return directCreateThreadCacheSlow();
    }
    return tc;
}
#endif
#endif // SCALANATIVE_MULTITHREADING_ENABLED

static inline void *directAllocFromSmallSlice(DirectSegment *seg,
                                              uint32_t sliceIdx, size_t reqSize,
                                              size_t slotSize) {
    DirectSmallSlice *sl = &seg->slices[sliceIdx];
    // Tier-1 slots are >= 64B and 64B-aligned multiples of 64, so rounding
    // `reqSize` up to 64B stays strictly within `[slot, slot + slotSize)` and
    // executes a single branchless SIMD burst with zero scalar tail.
    size_t zeroLen = (reqSize + 63U) & ~(size_t)63U;

    void *slot = sl->localFreeList;
    if (LIKELY(slot != NULL)) {
        void *next = *(void **)slot;
        sl->localFreeList = next;
        if (LIKELY(next != NULL)) {
            SN_DIRECT_PREFETCH_W(next);
        }
        sl->localAllocCount++;
        directSimdZeroAligned64(slot, zeroLen);
        return slot;
    }
    if (LIKELY(sl->bumpedCount < sl->capacitySlots)) {
        uintptr_t base =
            (uintptr_t)seg + ((size_t)sliceIdx << DIRECT_SLICE_SHIFT);
        slot = (void *)(base + (size_t)sl->bumpedCount * slotSize);
        sl->bumpedCount++;
        sl->localAllocCount++;
        if (LIKELY(sl->bumpedCount < sl->capacitySlots)) {
            SN_DIRECT_PREFETCH_W((void *)((uintptr_t)slot + slotSize));
        }
        if (!sl->sliceClean) {
            directSimdZeroAligned64(slot, zeroLen);
        }
        return slot;
    }
    // Slow refill: harvest entire remoteFreeList in one atomic exchange.
    void *remote = atomic_exchange_explicit(&sl->remoteFreeList, NULL,
                                            memory_order_acq_rel);
    if (remote != NULL) {
        uint32_t harvested = 0U;
        void *it = remote;
        while (it != NULL) {
            harvested++;
            it = *(void **)it;
        }
        sl->localAllocCount = (sl->localAllocCount > harvested)
                                  ? (sl->localAllocCount - harvested)
                                  : 0U;
        void *next = *(void **)remote;
        sl->localFreeList = next;
        if (next != NULL) {
            SN_DIRECT_PREFETCH_W(next);
        }
        sl->localAllocCount++;
        directSimdZeroAligned64(remote, zeroLen);
        return remote;
    }
    return NULL;
}

static void *directAllocSmall(size_t reqSize, size_t effSize,
                              size_t alignment) {
    uint32_t cls = directSmallClassForSize(effSize);
    size_t slotSize = directSlotSizeForClass(cls);
    // If an odd 1.5x class is not a multiple of a power-of-two `alignment`,
    // advance by 1 to the immediately following exact power-of-two class.
    if (UNLIKELY(alignment > 0U && (slotSize & (alignment - 1U)) != 0U &&
                 (cls + 1U) < DIRECT_SMALL_CLASSES)) {
        cls++;
        slotSize = directSlotSizeForClass(cls);
    }

    DirectThreadCache *tc = directGetThreadCache(true);
    if (UNLIKELY(tc == NULL)) {
        return NULL;
    }
    DirectSegment *seg = tc->activeSeg[cls];
    if (LIKELY(seg != NULL)) {
        uint32_t sliceIdx = tc->activeSliceIdx[cls];
        void *slot =
            directAllocFromSmallSlice(seg, sliceIdx, reqSize, slotSize);
        if (LIKELY(slot != NULL)) {
            return slot;
        }
        // Current slice is 100% full: detach cleanly so it self-reclaims on
        // the last free from any thread (zero full-list retention).
        directDetachSmallSlice(seg, sliceIdx);
        tc->activeSeg[cls] = NULL;
        tc->activeSliceIdx[cls] = 0U;
    }

    uint32_t newSliceIdx = 0U;
    bool allClean = false;
    DirectSegment *newSeg = directClaimSpan(1U, &newSliceIdx, &allClean);
    if (UNLIKELY(newSeg == NULL)) {
        return NULL;
    }
    DirectSmallSlice *sl = &newSeg->slices[newSliceIdx];
    atomic_store_explicit(&sl->remoteFreeList, NULL, memory_order_relaxed);
    atomic_store_explicit(&sl->abandonedLive, 0, memory_order_relaxed);
    sl->localFreeList = NULL;
    sl->localAllocCount = 0U;
    sl->bumpedCount = 0U;
    sl->capacitySlots = (uint16_t)(DIRECT_SLICE_SIZE / slotSize);
    sl->sizeClass = (uint8_t)cls;
    sl->sliceClean = allClean ? 1U : 0U;
    atomic_store_explicit(&sl->ownerTag, cls + 1U, memory_order_release);

    tc->activeSeg[cls] = newSeg;
    tc->activeSliceIdx[cls] = newSliceIdx;
    return directAllocFromSmallSlice(newSeg, newSliceIdx, reqSize, slotSize);
}

static void directFreeSmall(void *ptr) {
    DirectSegment *seg =
        (DirectSegment *)((uintptr_t)ptr & DIRECT_SEGMENT_MASK);
    uint32_t sliceIdx =
        (uint32_t)(((uintptr_t)ptr - (uintptr_t)seg) >> DIRECT_SLICE_SHIFT);
    DirectSmallSlice *sl = &seg->slices[sliceIdx];
    uint32_t tag = atomic_load_explicit(&sl->ownerTag, memory_order_acquire);
    uint32_t cls = (tag > 0U) ? (tag - 1U) : 0U;

    // Fast path: same-thread local free (0 atomics, 1 TLS load).
    DirectThreadCache *tc = directGetThreadCache(false);
    if (LIKELY(tc != NULL && cls < DIRECT_SMALL_CLASSES &&
               tc->activeSeg[cls] == seg &&
               tc->activeSliceIdx[cls] == sliceIdx)) {
        *(void **)ptr = sl->localFreeList;
        sl->localFreeList = ptr;
        if (sl->localAllocCount > 0U) {
            sl->localAllocCount--;
        }
        return;
    }

    // Cross-thread / Cleaner / detached-slice lock-free free:
    void *curHead =
        atomic_load_explicit(&sl->remoteFreeList, memory_order_acquire);
    for (;;) {
        if (curHead == DIRECT_REMOTE_ABANDONED) {
            // Detached full or thread-exited slice: exact 1 -> 0 transition
            // returns the slice to its Segment.
            int32_t prev = atomic_fetch_sub_explicit(&sl->abandonedLive, 1,
                                                     memory_order_acq_rel);
            if (prev == 1) {
                directReleaseSpan(seg, sliceIdx, 1U);
            }
            return;
        }
        *(void **)ptr = curHead;
        if (atomic_compare_exchange_weak_explicit(&sl->remoteFreeList, &curHead,
                                                  ptr, memory_order_release,
                                                  memory_order_acquire)) {
            return;
        }
    }
}

// =============================================================================
// Tier 2 (Medium) & Tier 3 (Huge) Allocation / Release + OS Page Purging
// =============================================================================
static void *directAllocHuge(size_t size, size_t alignment) {
    size_t pageSize = scalanative_direct_memory_page_size();
    size_t align = alignment > pageSize ? alignment : pageSize;
    size_t mapLen = (size + pageSize - 1U) & ~(pageSize - 1U);
    if (mapLen < size) {
        return NULL;
    }
#ifdef _WIN32
    if (align > pageSize) {
        void *ptr = _aligned_malloc(size, align);
        if (ptr != NULL) {
            memset(ptr, 0, size);
            directAccountCommittedAdd((uint64_t)size);
        }
        return ptr;
    }
    void *ptr =
        VirtualAlloc(NULL, mapLen, MEM_RESERVE | MEM_COMMIT, PAGE_READWRITE);
    if (ptr != NULL) {
        directAccountCommittedAdd((uint64_t)mapLen);
    }
    return ptr;
#else
    if (align > pageSize) {
        void *ptr = NULL;
        if (posix_memalign(&ptr, align, size) != 0 || ptr == NULL) {
            return NULL;
        }
        memset(ptr, 0, size);
        directAccountCommittedAdd((uint64_t)size);
        return ptr;
    }
    void *ptr = mmap(NULL, mapLen, PROT_READ | PROT_WRITE,
                     MAP_PRIVATE | MAP_ANON, -1, 0);
    if (ptr == MAP_FAILED) {
        return NULL;
    }
#if defined(__linux__) && defined(MADV_HUGEPAGE)
    if (mapLen >= ((size_t)2U << 20)) {
        (void)madvise(ptr, mapLen, MADV_HUGEPAGE);
    }
#endif
    directAccountCommittedAdd((uint64_t)mapLen);
    return ptr;
#endif
}

static void directFreeHuge(void *ptr, size_t size, size_t alignment) {
    size_t pageSize = scalanative_direct_memory_page_size();
    size_t align = alignment > pageSize ? alignment : pageSize;
    size_t mapLen = (size + pageSize - 1U) & ~(pageSize - 1U);
#ifdef _WIN32
    if (align > pageSize) {
        _aligned_free(ptr);
        directAccountCommittedSub((uint64_t)size);
        return;
    }
    VirtualFree(ptr, 0U, MEM_RELEASE);
    directAccountCommittedSub((uint64_t)mapLen);
#else
    if (align > pageSize) {
        free(ptr);
        directAccountCommittedSub((uint64_t)size);
        return;
    }
    munmap(ptr, mapLen);
    directAccountCommittedSub((uint64_t)mapLen);
#endif
}

static inline size_t directEffectiveSize(size_t size, size_t alignment) {
    return (alignment > size) ? alignment : size;
}

void *scalanative_direct_memory_alloc_aligned(size_t size, size_t alignment) {
    if (UNLIKELY(size == 0U)) {
        return NULL;
    }
    size_t effSize = directEffectiveSize(size, alignment);
    if (LIKELY(effSize <= DIRECT_SMALL_MAX_BYTES)) {
        return directAllocSmall(size, effSize, alignment);
    }
    if (size <= DIRECT_MEDIUM_MAX_BYTES && alignment <= DIRECT_SLICE_SIZE) {
        uint32_t slices =
            (uint32_t)((size + DIRECT_SLICE_SIZE - 1U) >> DIRECT_SLICE_SHIFT);
        uint32_t startIdx = 0U;
        bool allClean = false;
        DirectSegment *seg = directClaimSpan(slices, &startIdx, &allClean);
        if (UNLIKELY(seg == NULL)) {
            return NULL;
        }
        void *ptr =
            (void *)((uintptr_t)seg + ((size_t)startIdx << DIRECT_SLICE_SHIFT));
        if (!allClean) {
            size_t zeroLen = (size + 63U) & ~(size_t)63U;
            directSimdZeroAligned64(ptr, zeroLen);
        }
        return ptr;
    }
    return directAllocHuge(size, alignment);
}

void scalanative_direct_memory_free_aligned(void *ptr, size_t size,
                                            size_t alignment) {
    if (UNLIKELY(ptr == NULL || size == 0U)) {
        return;
    }
    size_t effSize = directEffectiveSize(size, alignment);
    if (LIKELY(effSize <= DIRECT_SMALL_MAX_BYTES)) {
        directFreeSmall(ptr);
        return;
    }
    if (size <= DIRECT_MEDIUM_MAX_BYTES && alignment <= DIRECT_SLICE_SIZE) {
        DirectSegment *seg =
            (DirectSegment *)((uintptr_t)ptr & DIRECT_SEGMENT_MASK);
        uint32_t startIdx =
            (uint32_t)(((uintptr_t)ptr - (uintptr_t)seg) >> DIRECT_SLICE_SHIFT);
        uint32_t slices =
            (uint32_t)((size + DIRECT_SLICE_SIZE - 1U) >> DIRECT_SLICE_SHIFT);
        directReleaseSpan(seg, startIdx, slices);
        return;
    }
    directFreeHuge(ptr, size, alignment);
}

#if defined(__linux__)
// Bare-metal Linux zeroes private anonymous pages on MADV_DONTNEED, allowing
// `DirectPageStore` to clear `dirtyMask` and skip user-space re-zeroing on
// reuse. Translation/sandbox layers (QEMU-user, Rosetta-for-Linux, gVisor) can
// return 0 without zeroing pages; probe once lazily and fail-closed if pages
// are not actually zeroed so direct buffers never expose stale data.
static bool directLinuxMadvDontNeedZeroes(void) {
    static _Atomic(int) cached = 0; // 0 = unprobed, 1 = zeroes, -1 = preserves
    int state = atomic_load_explicit(&cached, memory_order_acquire);
    if (LIKELY(state != 0)) {
        return state > 0;
    }
    int savedErrno = errno;
    size_t pageSize = scalanative_direct_memory_page_size();
    if (pageSize < sizeof(uint64_t)) {
        pageSize = 4096U;
    }
    void *probe = mmap(NULL, pageSize, PROT_READ | PROT_WRITE,
                       MAP_PRIVATE | MAP_ANON, -1, 0);
    if (probe == MAP_FAILED) {
        errno = savedErrno;
        return false;
    }
    volatile uint64_t *words = (volatile uint64_t *)probe;
    size_t lastIdx = (pageSize / sizeof(uint64_t)) - 1U;
    words[0] = 0xDEADBEEFCAFEBABEULL;
    words[lastIdx] = 0xCAFEBABEDEADBEEFULL;
    int rc = madvise(probe, pageSize, MADV_DONTNEED);
    bool zeroes = (rc == 0 && words[0] == 0ULL && words[lastIdx] == 0ULL);
    (void)munmap(probe, pageSize);
    if (rc != 0) {
        errno = savedErrno;
        return false;
    }
    int desired = zeroes ? 1 : -1;
    int expected = 0;
    if (atomic_compare_exchange_strong_explicit(&cached, &expected, desired,
                                                memory_order_acq_rel,
                                                memory_order_acquire)) {
        errno = savedErrno;
        return zeroes;
    }
    errno = savedErrno;
    return expected > 0;
}
#endif

// Lock-free idle/pressure OS page purge across all Segments:
// Temporarily claims eligible free+committed slices via CAS in `freeMask`
// BEFORE issuing OS purge syscalls (zero locks held across syscalls; concurrent
// allocators never touch a purging slice), coalescing contiguous runs into a
// single `madvise`/`VirtualFree` call.
uint64_t scalanative_direct_memory_purge_idle(bool forceAll) {
    uint64_t nowNs = directNowNs();
    uint64_t totalPurged = 0ULL;

    // On forced quota-pressure purge, also flush calling thread's cached small
    // slices back into Segments immediately.
    if (forceAll) {
        DirectThreadCache *tc = directGetThreadCache(false);
        if (tc != NULL) {
            for (uint32_t cls = 0U; cls < DIRECT_SMALL_CLASSES; cls++) {
                DirectSegment *s = tc->activeSeg[cls];
                if (s != NULL) {
                    uint32_t idx = tc->activeSliceIdx[cls];
                    directDetachSmallSlice(s, idx);
                    tc->activeSeg[cls] = NULL;
                    tc->activeSliceIdx[cls] = 0U;
                }
            }
        }
    }

    for (DirectSegment *seg =
             atomic_load_explicit(&directSegListHead, memory_order_acquire);
         seg != NULL; seg = seg->next) {
        uint64_t freeSnap =
            atomic_load_explicit(&seg->freeMask, memory_order_acquire);
        uint64_t commSnap =
            atomic_load_explicit(&seg->committedMask, memory_order_acquire);
        uint64_t cand = freeSnap & commSnap & DIRECT_USABLE_MASK;
        if (cand == 0ULL) {
            continue;
        }
        uint64_t eligible = 0ULL;
        uint64_t scan = cand;
        while (scan != 0ULL) {
            uint32_t idx = (uint32_t)__builtin_ctzll(scan);
            scan &= (scan - 1ULL);
            uint64_t fNs = atomic_load_explicit(&seg->freedAtNs[idx],
                                                memory_order_relaxed);
            if (forceAll || fNs == 0ULL ||
                (nowNs > fNs && (nowNs - fNs) >= DIRECT_IDLE_PURGE_NS)) {
                eligible |= (1ULL << idx);
            }
        }
        if (eligible == 0ULL) {
            continue;
        }
        uint64_t cur =
            atomic_load_explicit(&seg->freeMask, memory_order_acquire);
        uint64_t claimed = 0ULL;
        for (;;) {
            claimed = cur & eligible;
            if (claimed == 0ULL) {
                break;
            }
            if (atomic_compare_exchange_weak_explicit(
                    &seg->freeMask, &cur, cur & ~claimed, memory_order_acq_rel,
                    memory_order_acquire)) {
                break;
            }
        }
        if (claimed == 0ULL) {
            continue;
        }
        uint64_t rem = claimed;
        while (rem != 0ULL) {
            uint32_t start = (uint32_t)__builtin_ctzll(rem);
            uint32_t len = 1U;
            while (start + len < DIRECT_SLICES_PER_SEG &&
                   ((rem >> (start + len)) & 1ULL) != 0ULL) {
                len++;
            }
            uint64_t runMask = ((len == 64U) ? ~0ULL : ((1ULL << len) - 1ULL))
                               << start;
            rem &= ~runMask;
            void *addr = (void *)((uintptr_t)seg +
                                  ((size_t)start << DIRECT_SLICE_SHIFT));
            size_t bytes = (size_t)len << DIRECT_SLICE_SHIFT;
            bool purgedClean = false;
            bool ok = false;
#if defined(_WIN32)
            ok = (VirtualFree(addr, bytes, MEM_DECOMMIT) != 0);
            purgedClean = ok;
#elif defined(__linux__)
            ok = (madvise(addr, bytes, MADV_DONTNEED) == 0);
            purgedClean = ok && directLinuxMadvDontNeedZeroes();
#elif defined(__APPLE__) && defined(MADV_FREE_REUSABLE)
            ok = (madvise(addr, bytes, MADV_FREE_REUSABLE) == 0);
            // macOS MADV_FREE_REUSABLE may retain previous bytes if not
            // reclaimed before re-touch: keep `dirtyMask` set for zero safety.
            purgedClean = false;
#elif defined(MADV_DONTNEED)
            ok = (madvise(addr, bytes, MADV_DONTNEED) == 0);
            purgedClean = false;
#endif
            if (ok) {
                uint64_t prevC = atomic_fetch_and_explicit(
                    &seg->committedMask, ~runMask, memory_order_acq_rel);
                uint32_t cleared =
                    (uint32_t)__builtin_popcountll(prevC & runMask);
                uint64_t purgedBytes = (uint64_t)cleared << DIRECT_SLICE_SHIFT;
                directAccountCommittedSub(purgedBytes);
                totalPurged += purgedBytes;
                if (purgedClean) {
                    atomic_fetch_and_explicit(&seg->dirtyMask, ~runMask,
                                              memory_order_relaxed);
                }
            }
        }
        atomic_fetch_or_explicit(&seg->freeMask, claimed, memory_order_release);
    }
    return totalPurged;
}

#endif // !SN_DIRECT_USE_SYSTEM_ALLOC

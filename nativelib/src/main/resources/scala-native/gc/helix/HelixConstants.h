#ifndef HELIX_CONSTANTS_H
#define HELIX_CONSTANTS_H

#include <stddef.h>
#include <stdint.h>
#include "shared/GCTypes.h"
#include "shared/ThreadUtil.h"

// Forward-compatible shim for PR #5799 (`threadLocals.h` / `GC_ALLOC_INLINE`):
// Under LTO + multithreading + continuations (#5149), thread-locals must be
// read via `noinline` accessors and GC allocation entry points must not inline
// TLS addresses into suspending Scala frames. Once PR #5799 merges, `GCTypes.h`
// provides these macros directly and this `#ifndef` block becomes a no-op.
#if !defined(SN_THREAD_LOCALS_OUT_OF_LINE) &&                                  \
    defined(SCALANATIVE_LTO_ENABLED) &&                                        \
    defined(SCALANATIVE_MULTITHREADING_ENABLED) &&                             \
    (defined(__SCALANATIVE_DELIMCC_ONESHOT) ||                                 \
     defined(__SCALANATIVE_DELIMCC_MULTISHOT))
#define SN_THREAD_LOCALS_OUT_OF_LINE
#endif

#ifndef SN_THREAD_LOCAL_DEFINE
#ifdef SN_THREAD_LOCALS_OUT_OF_LINE
#define SN_THREAD_LOCAL_DECLARE(type, name)                                    \
    extern SN_ThreadLocal type name##_storage;                                 \
    type *name##_threadLocal(void)
#define SN_THREAD_LOCAL_DEFINE(threadLocal, linkage, type, name, ...)          \
    linkage threadLocal type name##_storage = __VA_ARGS__;                     \
    linkage __attribute__((noinline)) type *name##_threadLocal(void) {         \
        type *volatile address = &name##_storage;                              \
        return address;                                                        \
    }
#define SN_THREAD_LOCAL(name) (*name##_threadLocal())
#else
#define SN_THREAD_LOCAL_DECLARE(type, name)                                    \
    extern SN_ThreadLocal type name##_storage
#define SN_THREAD_LOCAL_DEFINE(threadLocal, linkage, type, name, ...)          \
    linkage threadLocal type name##_storage = __VA_ARGS__
#define SN_THREAD_LOCAL(name) name##_storage
#endif
#define SN_THREAD_LOCAL_DIRECT(name) name##_storage
#endif // !SN_THREAD_LOCAL_DEFINE

#ifndef GC_ALLOC_INLINE
#ifdef SN_THREAD_LOCALS_OUT_OF_LINE
#define GC_ALLOC_INLINE NOINLINE
#else
#define GC_ALLOC_INLINE INLINE
#endif
#endif // !GC_ALLOC_INLINE

// Cold slow-path calling conventions for allocation & barrier fast paths:
// - HELIX_BARRIER_SLOW_PATH: void slow paths (unaffected by LLVM D141020 %rax
//   bug); preserve_most + cold on POSIX aarch64/x86_64 across all Clang versions.
// - HELIX_ALLOC_SLOW_PATH: C-internal non-void alloc slow paths; preserve_most
//   on POSIX aarch64 or x86_64 Clang >= 17, cold otherwise.
// - HELIX_LVB_SLOW_PATH: cross-.bc/.c non-void read barriers; preserve_most
//   ONLY on POSIX aarch64 so .bc and .c agree on standard C ABI on x86_64
//   across Clang 15-22.
#if defined(SCALANATIVE_HELIX_PRESERVE_MOST) && defined(__clang__) &&          \
    (__clang_major__ >= 17) &&                                                 \
    (defined(__aarch64__) || defined(__x86_64__)) && !defined(_WIN32)
#define HELIX_BARRIER_SLOW_PATH __attribute__((preserve_most, cold))
#else
#define HELIX_BARRIER_SLOW_PATH __attribute__((cold))
#endif

#if defined(SCALANATIVE_HELIX_PRESERVE_MOST) && defined(__clang__) &&          \
    (__clang_major__ >= 17) &&                                                 \
    (defined(__aarch64__) || defined(__x86_64__)) && !defined(_WIN32)
#define HELIX_ALLOC_SLOW_PATH __attribute__((preserve_most, cold))
#else
#define HELIX_ALLOC_SLOW_PATH __attribute__((cold))
#endif

#if defined(SCALANATIVE_HELIX_PRESERVE_MOST) && defined(__clang__) &&          \
    (__clang_major__ >= 17) && defined(__aarch64__) && !defined(_WIN32)
#define HELIX_LVB_SLOW_PATH __attribute__((preserve_most, cold))
#else
#define HELIX_LVB_SLOW_PATH __attribute__((cold))
#endif

// Object alignment (must be >= 8 so forwarding tag 0x3 never collides).
#define HELIX_ALLOC_ALIGNMENT ((size_t)8)
#define HELIX_ALLOC_ALIGNMENT_SHIFT 3
#define HELIX_ALLOC_ALIGNMENT_MASK (~(HELIX_ALLOC_ALIGNMENT - 1))

// Hardware coherence / spatial-prefetcher cache-line isolation size (PR #5792):
// 128B on Apple Silicon arm64, 64B elsewhere.
#ifndef HELIX_CACHE_LINE_SIZE
#if defined(__APPLE__) && defined(__aarch64__)
#define HELIX_CACHE_LINE_SIZE 128
#else
#define HELIX_CACHE_LINE_SIZE 64
#endif
#endif

// Forwarding tag placed in the low 2 bits of the first word of an object
// header. In Scala Native:
// - Compact header lockWord uses tags 00 (unlocked), 01 (lightweight), 10
// (inflated).
// - Non-compact header stores an 8-byte aligned Rtti* (low 3 bits = 000).
// Tag 11 (0x3) is unused in every header mode and 8-byte aligned copies have
// low 3 bits = 0.
#define HELIX_FORWARDING_TAG ((uintptr_t)0x3ULL)
#define HELIX_FORWARDING_MASK (~((uintptr_t)0x3ULL))

// Card granularity: 512 bytes (Paper Section 3.3 & 4.1).
#define HELIX_CARD_SHIFT 9
#define HELIX_CARD_SIZE ((size_t)1 << HELIX_CARD_SHIFT)

// Live/Alloc bitmap granularity: 1 bit per 8 bytes = 1.56% of heap (Paper
// Section 3.1).
#define HELIX_BITMAP_GRANULARITY_SHIFT 3
#define HELIX_BITMAP_GRANULARITY ((size_t)1 << HELIX_BITMAP_GRANULARITY_SHIFT)

// Page-centric Old marking span geometry: 8 KiB spans (1024 granules = 16
// uint64_t bitmap words = 128 bytes = 1 Apple Silicon / 2 x86 cache lines).
#define HELIX_SPAN_SHIFT 13U
#define HELIX_SPAN_SIZE ((size_t)1 << HELIX_SPAN_SHIFT)
#define HELIX_SPAN_GRANULES (HELIX_SPAN_SIZE >> HELIX_BITMAP_GRANULARITY_SHIFT)
#define HELIX_SPAN_WORDS (HELIX_SPAN_GRANULES >> 6)

// Packed 16-bit per-span Green Tea marking state (0.024% of heap):
// - bits 15..14: queue state (IDLE / SINGLE representative / MULTI batch)
// - bits 9..0:   representative granule offset inside the 8 KiB span (0..1023)
#define HELIX_SPAN_STATE_MASK ((uint16_t)0xC000U)
#define HELIX_SPAN_STATE_IDLE ((uint16_t)0x0000U)
#define HELIX_SPAN_STATE_SINGLE ((uint16_t)0x4000U)
#define HELIX_SPAN_STATE_MULTI ((uint16_t)0x8000U)
#define HELIX_SPAN_REP_MASK ((uint16_t)0x03FFU)

// Group-wise reclamation parameters (Paper Section 3.2 & 3.3).

// Bitmask flags for scalanative_GC_helix_evac_active (field 0 of
// HelixBarrierState). Fast paths check `evacActive != 0`, so zero LLVM IR
// changes are required while allowing concurrent Young GC and Old Phase 4.
#define HELIX_EVAC_FLAG_NONE 0U
#define HELIX_EVAC_FLAG_YOUNG (1U << 0)
#define HELIX_EVAC_FLAG_OLD (1U << 1)
#define HELIX_MAX_GROUPS 16
#define HELIX_DEFAULT_LIVE_THRESHOLD 0.85
#define HELIX_DEFAULT_YOUNG_RATIO 0.85
#define HELIX_DEFAULT_OLD_TRIGGER_RATIO 0.65
#define HELIX_DEFAULT_YOUNG_TRIGGER_RATIO 0.25

// CRDT encoding: 4 bytes per 512B card = 0.78% of heap (Paper Section 3.3).
// Each uint32_t holds up to two 16-bit target region IDs.
// 0xFFFF = empty slot, 0xFFFFFFFF = overflow (-1, card must be rescanned).
#define HELIX_CRDT_EMPTY_ID ((uint16_t)0xFFFFU)
#define HELIX_CRDT_EMPTY_ENTRY ((uint32_t)0xFFFFFFFFU - 1U)
// Actually encode empty entry as (0xFFFF << 16 | 0xFFFF) = 0xFFFFFFFF? No!
// Keep 0x00000000 as empty (zero-initialized mmap!) by storing (regionId + 1)
// in each 16-bit lane, and 0xFFFFFFFF (-1) as overflow!
// Max regions supported by 16-bit lane: 65534 (0 = empty, 1..65534 =
// regionId+1, 0xFFFF = overflow).
#define HELIX_CRDT_LANE_EMPTY ((uint16_t)0x0000U)
#define HELIX_CRDT_OVERFLOW ((uint32_t)0xFFFFFFFFU)
#define HELIX_CRDT_MAX_REGIONS 65534U

// Region sizing: adaptive power-of-2 default targeting ~2,048 regions across
// `(minHeap + maxHeap) / 2` (bounded so `minHeap` retains >= 32 regions),
// configurable via GarbageCollectorConfig.withRegionSize / GC_HELIX_REGION_SIZE
// (256 KB .. 128 MB). 256 KB minimum keeps metadata small on compact heaps;
// 128 MB maximum supports multi-terabyte heaps (exact 16-bit CRDT up to 8 TB
// and graceful overflow beyond) while bounding STW region loops to O(1).
#define HELIX_MIN_REGION_SHIFT 18U          // 256 KB
#define HELIX_MAX_REGION_SHIFT 27U          // 128 MB
#define HELIX_TARGET_REGION_COUNT_SHIFT 11U // 2,048 target regions
#define HELIX_MIN_INITIAL_REGIONS_SHIFT 5U  // >= 32 initial regions
#define HELIX_MIN_HEAP_SIZE ((size_t)4 * 1024 * 1024)
#define HELIX_DEFAULT_MIN_HEAP_SIZE ((size_t)32 * 1024 * 1024)

// Thread-local allocation buffers and SATB buffers.
#define HELIX_TLAB_MIN_REFILL ((size_t)16 * 1024)
#define HELIX_TLAB_MAX_REFILL ((size_t)64 * 1024)
#define HELIX_PLAB_MIN_SIZE ((size_t)4 * 1024)
#define HELIX_PLAB_SIZE ((size_t)32 * 1024)
#define HELIX_SATB_BUFFER_CAPACITY 256

// Generational promotion policy: objects surviving this many young cycles
// promote to old.
#define HELIX_PROMOTION_AGE 2

// Maximum GC workers (including chasing mode burst workers).
#define HELIX_MAX_GC_THREADS 64

// Minimum free regions kept reserved for emergency copying/promotion.
#define HELIX_MIN_FREE_RESERVE_REGIONS 2

static inline size_t Helix_AlignUp(size_t value, size_t alignment) {
    return (value + alignment - 1) & ~(alignment - 1);
}

#endif // HELIX_CONSTANTS_H

#ifndef HELIX_CONSTANTS_H
#define HELIX_CONSTANTS_H

#include <stddef.h>
#include <stdint.h>
#include "shared/GCTypes.h"
#if !defined(SCALANATIVE_MULTITHREADING_ENABLED) &&                            \
    (defined(SCALANATIVE_GC_HELIX_NO_MMU) || defined(TARGET_PLAYDATE))
#ifndef SN_ThreadLocal
#define SN_ThreadLocal
#endif
#else
#include "shared/ThreadUtil.h"
#endif

// Forward-compatible shim for `threadLocals.h`:
// Under LTO + multithreading + continuations (#5149), thread-locals must be
// read via `noinline` accessors and GC allocation entry points must not inline
// TLS addresses into suspending Scala frames. Once `threadLocals.h` provides
// `SN_THREAD_LOCAL_DEFINE` directly, this `#ifndef` block becomes a no-op.
#if !defined(SN_THREAD_LOCALS_OUT_OF_LINE) &&                                  \
    defined(SCALANATIVE_LTO_ENABLED) &&                                        \
    defined(SCALANATIVE_MULTITHREADING_ENABLED) &&                             \
    (defined(__SCALANATIVE_DELIMCC_ONESHOT) ||                                 \
     defined(__SCALANATIVE_DELIMCC_MULTISHOT))
#define SN_THREAD_LOCALS_OUT_OF_LINE
#endif

#ifndef SN_THREAD_LOCAL_DEFINE
#ifdef SN_THREAD_LOCALS_OUT_OF_LINE
#define SN_THREAD_LOCAL_DECLARE_LINKAGE(linkage, type, name)                   \
    extern linkage SN_ThreadLocal type name##_storage;                         \
    linkage type *name##_threadLocal(void)
#define SN_THREAD_LOCAL_DECLARE(type, name)                                    \
    SN_THREAD_LOCAL_DECLARE_LINKAGE(, type, name)
#define SN_THREAD_LOCAL_DEFINE(threadLocal, linkage, type, name, ...)          \
    linkage threadLocal type name##_storage = __VA_ARGS__;                     \
    linkage __attribute__((noinline)) type *name##_threadLocal(void) {         \
        type *volatile address = &name##_storage;                              \
        return address;                                                        \
    }
#define SN_THREAD_LOCAL(name) (*name##_threadLocal())
#else
#define SN_THREAD_LOCAL_DECLARE_LINKAGE(linkage, type, name)                   \
    extern linkage SN_ThreadLocal type name##_storage
#define SN_THREAD_LOCAL_DECLARE(type, name)                                    \
    SN_THREAD_LOCAL_DECLARE_LINKAGE(, type, name)
#define SN_THREAD_LOCAL_DEFINE(threadLocal, linkage, type, name, ...)          \
    linkage threadLocal type name##_storage = __VA_ARGS__
#define SN_THREAD_LOCAL(name) name##_storage
#endif
#define SN_THREAD_LOCAL_DIRECT(name) name##_storage
#endif // !SN_THREAD_LOCAL_DEFINE

// Helix-specific allocation fast-path inlining macro: honors
// `SN_THREAD_LOCALS_OUT_OF_LINE` (LTO + MT + continuations) and
// `__OPTIMIZE_SIZE__` with `NOINLINE`, keeping `INLINE` otherwise without
// being shadowed by `shared/GCTypes.h`'s `GC_ALLOC_INLINE`.
#if defined(SN_THREAD_LOCALS_OUT_OF_LINE) || defined(__OPTIMIZE_SIZE__)
#define HELIX_GC_ALLOC_INLINE NOINLINE
#elif defined(__clang__)
#define HELIX_GC_ALLOC_INLINE LTO_INLINE
#else
#define HELIX_GC_ALLOC_INLINE
#endif

// Cold slow-path calling conventions for allocation & barrier fast paths:
// - HELIX_BARRIER_SLOW_PATH: void slow paths (unaffected by LLVM D141020 %rax
//   bug); preserve_most + cold on POSIX aarch64/x86_64 across all Clang
//   versions.
// - HELIX_ALLOC_SLOW_PATH: C-internal non-void alloc slow paths; cold with the
//   C calling convention, so that the fast paths can tail-call them. A
//   preserve_most callee is never a tail call of a C function.
// - HELIX_LVB_SLOW_PATH: cross-.bc/.c non-void read barriers; preserve_most
//   ONLY on POSIX aarch64 so .bc and .c agree on standard C ABI on x86_64
//   across Clang 15-22.
#if defined(SCALANATIVE_HELIX_PRESERVE_MOST) && defined(__clang__) &&          \
    (__clang_major__ >= 17) && (UINTPTR_MAX == UINT64_MAX) &&                  \
    (defined(__aarch64__) || defined(__x86_64__)) && !defined(_WIN32)
#define HELIX_BARRIER_SLOW_PATH __attribute__((preserve_most, cold))
#else
#define HELIX_BARRIER_SLOW_PATH __attribute__((cold))
#endif

#define HELIX_ALLOC_SLOW_PATH __attribute__((cold))

#if defined(SCALANATIVE_HELIX_PRESERVE_MOST) && defined(__clang__) &&          \
    (__clang_major__ >= 17) && (UINTPTR_MAX == UINT64_MAX) &&                  \
    defined(__aarch64__) && !defined(_WIN32)
#define HELIX_LVB_SLOW_PATH __attribute__((preserve_most, cold))
#else
#define HELIX_LVB_SLOW_PATH __attribute__((cold))
#endif

// The load barriers `scalanative_GC_helix_load_barrier` and `..._wide` change
// only %rax and %r11 of the general purpose registers, in every build for
// x86-64 but Windows. The generated code calls them as `preserve_mostcc`
// functions there, see `loadBarrierKeepsRegisters` in `HelixLLVMCodeGen`.
#if (UINTPTR_MAX == UINT64_MAX) && defined(__x86_64__) && !defined(_WIN32) &&  \
    !defined(__CYGWIN__)
#define HELIX_LVB_KEEPS_REGISTERS
#endif

// The definitions have to agree with these calls: an optimizer that sees both,
// as in LTO, removes calls of another convention. A compiler without the
// attribute may leave it out, it calls them like any other function.
#if defined(HELIX_LVB_KEEPS_REGISTERS) && defined(__clang__)
#define HELIX_LOAD_BARRIER __attribute__((preserve_most, cold))
#else
#define HELIX_LOAD_BARRIER HELIX_LVB_SLOW_PATH
#endif

// Explicit cold-path codegen attribute (optimizes for size and places cold
// diagnostic, lifecycle, and Full-STW functions in `.text.unlikely` away from
// hot mutator and barrier instruction-cache lines). Never combine with
// `inline`.
#ifndef HELIX_COLD
#if defined(__GNUC__) || defined(__clang__)
#define HELIX_COLD __attribute__((cold))
#else
#define HELIX_COLD
#endif
#endif

// Explicit cold-path audit annotation consumed by Static Gate 7
// (`scripts/check-helix-calls.py`) to mark verified non-fast-path slow/timeout
// helpers reachable from barrier/state-switch/STW-coordinator roots.
#if defined(__clang__)
#define HELIX_CALLS_CHECKED __attribute__((annotate("helix_calls_checked")))
#else
#define HELIX_CALLS_CHECKED
#endif

#if defined(SCALANATIVE_HELIX_COMPRESSED_REFS) && (UINTPTR_MAX != UINT64_MAX)
#error                                                                         \
    "SCALANATIVE_HELIX_COMPRESSED_REFS is only supported on 64-bit targets (32-bit targets already use native 4-byte references)"
#endif

// 32-bit Compressed Object References (`SCALANATIVE_HELIX_COMPRESSED_REFS`,
// 64-bit adaptive Shift=3 (<= ~31 GiB, 8B align) or Shift=4 (<= ~62 GiB, 16B
// align); keep in sync with codegen.CompressedReferences):
//   - 0x00000000             : NULL
//   - 0x00000001..0x000FFFFF : uninhabited low guard band (rejects small 32-bit
//                              integers & 48/52-bit upper pointer halves during
//                              conservative custom-root scans; zero RAM cost)
//   - 0x00100000..0xF7FFFFFF : GC heap (`heapDecodeBase + (enc << shift)`)
//   - 0xF8000000..0xFFEFFFFF : static binary sections (`__sn_strings`,
//                              `__sn_classinfo`, `__sn_globals`)
//   - 0xFFF00000..0xFFFFFFFF : cold off-heap dynamic table (`SafeZone`,
//                              `scalanative_object_set_rtti`, 1M slots)
// Bit 30 in `Rtti.refFieldOffsets` marks wide 64-bit reference fields
// (`java.lang.String.value`, `java.lang.Class`, stack-allocated lambdas),
// keeping static string literals & C StringObject layout unchanged.
#ifndef SCALANATIVE_HELIX_COMPRESSED_SHIFT
#define SCALANATIVE_HELIX_COMPRESSED_SHIFT 3U
#endif
#define HELIX_COMPRESSED_SHIFT ((uint32_t)SCALANATIVE_HELIX_COMPRESSED_SHIFT)
#define HELIX_COMPRESSED_STATIC_TAG ((uint32_t)0xF8000000U)
#define HELIX_COMPRESSED_OFFHEAP_TAG ((uint32_t)0xFFF00000U)
#ifdef SCALANATIVE_HELIX_COMPRESSED_ZERO_BASE
// Zero-based references (`codegen.CompressedReferences`): both decode bases
// are 0, so a reference decodes to `enc << shift` without a load, whatever it
// refers to, and null needs no test. The sections of a position dependent
// executable lie below 2 GiB, and the heap is reserved above:
//   - 0x00000000           : NULL
//   - .. below 2 GiB       : static binary sections
//   - 2 GiB .. OFFHEAP_TAG : GC heap (up to ~30 GiB / ~62 GiB)
//   - 0xFFF00000..         : off-heap dynamic table, as above
#define HELIX_COMPRESSED_HEAP_MIN_ADDR ((uintptr_t)1U << 31U)
#define HELIX_COMPRESSED_HEAP_MIN_ENC                                          \
    ((uint32_t)(HELIX_COMPRESSED_HEAP_MIN_ADDR >> HELIX_COMPRESSED_SHIFT))
#define HELIX_COMPRESSED_HEAP_END_ENC HELIX_COMPRESSED_OFFHEAP_TAG
#define HELIX_COMPRESSED_MAX_STATIC_BYTES HELIX_COMPRESSED_HEAP_MIN_ADDR
// What references with bases reach. A larger heap size that was asked for is
// an error, one between the two limits is lowered to what is in reach here.
#define HELIX_COMPRESSED_MAX_ASKED_HEAP_BYTES                                  \
    ((uint64_t)(HELIX_COMPRESSED_STATIC_TAG - (uint32_t)0x00100000U)           \
     << HELIX_COMPRESSED_SHIFT)
#else
#define HELIX_COMPRESSED_HEAP_MIN_ENC ((uint32_t)0x00100000U)
#define HELIX_COMPRESSED_HEAP_END_ENC HELIX_COMPRESSED_STATIC_TAG
#define HELIX_COMPRESSED_MAX_STATIC_BYTES                                      \
    ((uint64_t)(HELIX_COMPRESSED_OFFHEAP_TAG - HELIX_COMPRESSED_STATIC_TAG)    \
     << HELIX_COMPRESSED_SHIFT)
#endif
#define HELIX_COMPRESSED_MAX_HEAP_BYTES                                        \
    ((uint64_t)(HELIX_COMPRESSED_HEAP_END_ENC - HELIX_COMPRESSED_HEAP_MIN_ENC) \
     << HELIX_COMPRESSED_SHIFT)
#ifndef HELIX_COMPRESSED_MAX_ASKED_HEAP_BYTES
#define HELIX_COMPRESSED_MAX_ASKED_HEAP_BYTES HELIX_COMPRESSED_MAX_HEAP_BYTES
#endif
#define HELIX_COMPRESSED_OFFHEAP_MAX_SLOTS                                     \
    ((size_t)(0x100000000ULL - (uint64_t)HELIX_COMPRESSED_OFFHEAP_TAG))
#define HELIX_REF_OFFSET_WIDE_BIT ((int32_t)0x40000000)

_Static_assert(HELIX_COMPRESSED_SHIFT == 3U || HELIX_COMPRESSED_SHIFT == 4U,
               "SCALANATIVE_HELIX_COMPRESSED_SHIFT must be 3 (8B) or 4 (16B)");
_Static_assert(HELIX_COMPRESSED_HEAP_MIN_ENC > 0U &&
                   HELIX_COMPRESSED_HEAP_MIN_ENC < HELIX_COMPRESSED_STATIC_TAG,
               "Compressed heap tag range must be non-empty and non-zero");
_Static_assert(HELIX_COMPRESSED_STATIC_TAG < HELIX_COMPRESSED_OFFHEAP_TAG,
               "Compressed static tag range must precede off-heap tag range");

// Object alignment (8B for wide/Shift=3, 16B for Shift=4 so forwarding tag 0x3
// never collides and compressed references address up to ~31 GiB / ~62 GiB).
#ifdef SCALANATIVE_HELIX_COMPRESSED_REFS
#define HELIX_ALLOC_ALIGNMENT_SHIFT HELIX_COMPRESSED_SHIFT
#else
#define HELIX_ALLOC_ALIGNMENT_SHIFT 3U
#endif
#define HELIX_ALLOC_ALIGNMENT ((size_t)1U << HELIX_ALLOC_ALIGNMENT_SHIFT)
#define HELIX_ALLOC_ALIGNMENT_MASK (~(HELIX_ALLOC_ALIGNMENT - 1))

#ifdef SCALANATIVE_HELIX_COMPRESSED_REFS
typedef uint32_t HelixRef_t;
typedef _Atomic(uint32_t) HelixAtomicRef_t;
#else
typedef uintptr_t HelixRef_t;
typedef _Atomic(uintptr_t) HelixAtomicRef_t;
#endif

#include "HelixCacheLine.h"

// Forwarding tag placed in the low 2 bits of the first word of an object
// header. In Scala Native:
// - Compact header lockWord uses tags 00 (unlocked), 01 (lightweight), 10
// (inflated).
// - Non-compact header stores an 8-byte aligned Rtti* (low 3 bits = 000).
// Tag 11 (0x3) is unused in every header mode and 8-byte aligned copies have
// low 3 bits = 0.
#define HELIX_FORWARDING_TAG ((uintptr_t)0x3U)
#define HELIX_FORWARDING_MASK (~((uintptr_t)0x3U))

// Dual-domain evacActive bitmask (stored in HelixBarrierState.evacActive;
// Lower.scala & C fast paths check `evacActive != 0` with zero ABI change).
#define HELIX_EVAC_ACTIVE_NONE ((uint8_t)0x0U)
#define HELIX_EVAC_ACTIVE_YOUNG ((uint8_t)0x1U)
#define HELIX_EVAC_ACTIVE_OLD ((uint8_t)0x2U)

// Dual-domain cyclePinned bitmask (stored in HelixRegion.cyclePinned;
// preserves sizeof(HelixRegion) == 64).
#define HELIX_CYCLE_PIN_NONE ((uint8_t)0x0U)
#define HELIX_CYCLE_PIN_YOUNG ((uint8_t)0x1U)
#define HELIX_CYCLE_PIN_OLD_GROUP ((uint8_t)0x2U)

// Physical page decay states for FREE regions (stored in
// HelixRegion.decayState; preserves sizeof(HelixRegion) == 64):
//   DIRTY -> hot physical pages (may contain stale non-zero bytes)
//   MUZZY -> lazily advised reusable (Linux MADV_FREE / macOS
//            MADV_FREE_REUSABLE / Windows MEM_RESET; preserves dirtyLimit)
//   CLEAN -> OS-zeroed unbacked pages (fresh or Linux MADV_DONTNEED;
//            dirtyLimit == base)
#define HELIX_REGION_DECAY_DIRTY ((uint8_t)0U)
#define HELIX_REGION_DECAY_MUZZY ((uint8_t)1U)
#define HELIX_REGION_DECAY_CLEAN ((uint8_t)2U)

// Dual-domain evacuation abort isolation (YOUNG vs OLD CSet).
#define HELIX_EVAC_DOMAIN_YOUNG 0U
#define HELIX_EVAC_DOMAIN_OLD 1U
#define HELIX_EVAC_DOMAIN_COUNT 2U

// Phase 4.2 chunk granularity for cursor-resumable preemptive Old Group evac:
// 64 KiB slices bound preemption latency to <50us even on 128 MB regions while
// improving multi-worker load balance on uneven live-density regions.
#define HELIX_OLD_EVAC_CHUNK_SHIFT 16U
#define HELIX_OLD_EVAC_CHUNK_SIZE ((size_t)1U << HELIX_OLD_EVAC_CHUNK_SHIFT)

// Card granularity: 512 bytes (shared by CRDT and Young/Old remembered sets).
#define HELIX_CARD_SHIFT 9
#define HELIX_CARD_SIZE ((size_t)1 << HELIX_CARD_SHIFT)

// Card-aligned binary strip-mining parameters for huge Object[] arrays:
// threshold = 4096 elements; alignment = 128 elems under 32-bit compressed
// refs (4B) or 64 elems under 64-bit wide refs (8B), guaranteeing disjoint
// 512B cards across parallel workers (zero CRDT CAS false sharing).
#define HELIX_ARRAY_SLICE_THRESHOLD 4096U
#define HELIX_CARD_REF_ELEMS (HELIX_CARD_SIZE / sizeof(HelixRef_t))
_Static_assert((HELIX_CARD_REF_ELEMS & (HELIX_CARD_REF_ELEMS - 1U)) == 0U &&
                   HELIX_CARD_REF_ELEMS > 0U,
               "HELIX_CARD_REF_ELEMS must be a power of 2");

// Three-state card byte encoding (formally verified in
// HelixDeltaDemotion.lean/.tla and genmc/delta_demotion_dpor.c):
// - CLEAN (0): clean card.
// - DIRTY (1): written by the 2-instruction inline LLVM post-write barrier
//   (`store atomic i8 1, ptr &cardTableBias[slot >> 9] monotonic`, i.e., C11
//   `memory_order_relaxed`), `HelixBarrier_MarkCardsRange`, and Phase 4.2/4.3b
//   copies; carries BOTH Old->Young and unrouted Old->Old refs.
// - YOUNG_ONLY (2): carried-over Old->Young card already demoted into future
//   `groupRSets[dstG]`; scanned by Young GC (`!= 0`), skipped by subsequent
//   Old Phase 4.3 groups (`!= DIRTY`). Installed strictly via
//   `CAS(CLEAN -> YOUNG_ONLY)` so a concurrent mutator relaxed `store 1` is
//   never downgraded and remains C11/LLVM-IR race-free.
#define HELIX_CARD_CLEAN ((uint8_t)0U)
#define HELIX_CARD_DIRTY ((uint8_t)1U)
#define HELIX_CARD_YOUNG_ONLY ((uint8_t)2U)

// Two-Gear parallel card-cursor quanta (formally verified via Brent's Theorem
// in HelixWorkSpan.lean & Z3 SMT in scripts/check-helix-workspan.py):
// - Fine Gear: 64 cards (32 KiB) bounds single-claim span S regardless of
//   regionSize (256 KB .. 128 MB) or Humongous array span.
// - Young CSet clear slice: 8192 cards (8 KiB memset = 4 MiB Young CSet slice)
//   to eliminate youngCardCursor CAS contention on multi-GB Young CSets.
#define HELIX_CARD_FINE_BATCH ((size_t)64U)
#define HELIX_CARD_CSET_CLEAR_BATCH ((size_t)8192U)

// Roofline STW root-scan wakeup gate constants (128 KiB per worker matches
// ~30-40 us OS condvar wakeup latency so tiny root sets stay single-threaded).
#define HELIX_STW_ROOT_WAKEUP_BYTES ((size_t)131072U)
#define HELIX_STW_MUTATOR_EST_BYTES ((size_t)8192U)
#define HELIX_STW_SPECIAL_EST_BYTES ((size_t)4096U)
// Microarchitectural cache-line false-sharing invariants:
// Card tables are 1 byte/card, so claiming fine batches in multiples of 64
// cards aligns concurrent worker card-table writes to 64B cache-line
// boundaries and prevents cross-worker MESI HITM bouncing.
_Static_assert(
    (HELIX_CARD_FINE_BATCH % 64U) == 0U,
    "HELIX_CARD_FINE_BATCH must be a multiple of 64 cards (64B cache line)");
_Static_assert(
    (HELIX_CARD_CSET_CLEAR_BATCH % HELIX_CACHE_LINE_SIZE) == 0U,
    "HELIX_CARD_CSET_CLEAR_BATCH must be a hardware cache-line multiple");

// Live/Alloc bitmap granularity: 1 bit per alignment granule (1.56% at 8B,
// 0.78% at 16B Shift=4).
#define HELIX_BITMAP_GRANULARITY_SHIFT HELIX_ALLOC_ALIGNMENT_SHIFT
#define HELIX_BITMAP_GRANULARITY ((size_t)1U << HELIX_BITMAP_GRANULARITY_SHIFT)

// Page-centric Old marking span geometry: 1024 granules = 16 uint64_t bitmap
// words (8 KiB spans at 8B align; 16 KiB spans at 16B Shift=4 align).
#define HELIX_SPAN_SHIFT (10U + HELIX_BITMAP_GRANULARITY_SHIFT)
#define HELIX_SPAN_SIZE ((size_t)1U << HELIX_SPAN_SHIFT)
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

// Group-wise reclamation parameters (per-cycle group cap and occupancy ratios).
// Up to 32 groups (per-group RSets are lazily mapped ONLY for active groups
// 0..groupCount-1, so extra capacity costs 0 RAM unless tight/large heaps split
// Old evacuation into finer groups). Per-group live bytes are bounded
// continuously at `clamp(heapBytes / 8, regionSize, 256 MiB)` (`256 MiB`
// ceiling for >= 2 GiB heaps) to bound single-group evacuation time and STW
// tail.
#define HELIX_MAX_GROUPS 32
#define HELIX_OLD_GROUP_MAX_LIVE_BYTES ((size_t)256U << 20)
#define HELIX_DEFAULT_LIVE_THRESHOLD 0.85
#define HELIX_DEFAULT_YOUNG_RATIO 0.85
#define HELIX_DEFAULT_OLD_TRIGGER_RATIO 0.65
#define HELIX_DEFAULT_YOUNG_TRIGGER_RATIO 0.25
// Adaptive Young generation ratio bounds (fraction of non-Old space,
// configurable via GC_HELIX_MIN_YOUNG_RATIO / GC_HELIX_MAX_YOUNG_RATIO).
#define HELIX_DEFAULT_MIN_YOUNG_RATIO 0.25
#define HELIX_DEFAULT_MAX_YOUNG_RATIO 0.50

// Idle physical-page decay cadence (1.5s) and optional periodic GC interval
// clamps (10ms floor .. 24h cap, shared by env parser and runtime setter).
#define HELIX_IDLE_DECAY_INTERVAL_NS ((uint64_t)1500000000ULL)
// Old GCs closer together than this release the regions they free only once per
// interval (see `HelixHeap_DecayAfterOldGC`): returning them to the OS after
// every cycle only makes the program fault the same pages in again.
#define HELIX_OLD_GC_RECURRING_NS (2ULL * HELIX_IDLE_DECAY_INTERVAL_NS)
#define HELIX_PERIODIC_GC_MIN_NS ((uint64_t)10000000ULL)
#define HELIX_PERIODIC_GC_MAX_NS ((uint64_t)86400000000000ULL)

// CRDT encoding: 4 bytes per 512B card = 0.78% of heap.
// Each uint32_t packs two 16-bit lanes holding (regionId + 1) so zero-filled
// mmap memory represents empty entries without an initialization pass.
// Lane values: 0 = empty, 1..65534 = regionId + 1, 0xFFFFFFFF = overflow
// (card must be rescanned during remembered-set construction).
#define HELIX_CRDT_LANE_EMPTY ((uint16_t)0x0000U)
#define HELIX_CRDT_OVERFLOW ((uint32_t)0xFFFFFFFFU)
#define HELIX_CRDT_MAX_REGIONS 65534U

// Region sizing: adaptive power-of-2 default targeting ~2,048 regions across
// `(minHeap + maxHeap) / 2` (bounded so initial heaps retain >= 32 regions:
// floored at 128 KB on 64-bit standard targets so 4 MB heaps get 32 regions,
// and floored at 16 KB micro-regions [16-64 KB] on 32-bit / No-MMU / embedded /
// Playdate targets so 1-4 MB heaps get 64-256 regions), configurable via
// GarbageCollectorConfig.withRegionSize / GC_HELIX_REGION_SIZE (16 KB .. 128 MB
// on micro-region targets; 128 KB .. 128 MB on 64-bit standard targets).
// Compact <= 16 MB 64-bit heaps default to 128 KB (128 regions at 16 MB),
// >= 32 MB heaps keep >= 256 KB via `HelixHeap_ChooseRegionShift`, and 128 MB
// maximum supports multi-terabyte heaps (exact 16-bit CRDT up to 8 TB and
// graceful overflow beyond) while keeping region loops bounded.
#define HELIX_MICRO_REGION_SHIFT 14U        // 16 KB (32-bit / No-MMU / MCU)
#define HELIX_STANDARD_MIN_REGION_SHIFT 17U // 128 KB (64-bit standard floor)
#if (UINTPTR_MAX == UINT32_MAX) || defined(SCALANATIVE_GC_HELIX_NO_MMU) ||     \
    defined(SCALANATIVE_GC_HELIX_EMBEDDED) || defined(TARGET_PLAYDATE)
#define HELIX_MIN_REGION_SHIFT HELIX_MICRO_REGION_SHIFT
#define HELIX_MIN_HEAP_SIZE ((size_t)1 * 1024 * 1024)
#define HELIX_DEFAULT_MIN_HEAP_SIZE ((size_t)4 * 1024 * 1024)
#else
#define HELIX_MIN_REGION_SHIFT HELIX_STANDARD_MIN_REGION_SHIFT
#define HELIX_MIN_HEAP_SIZE ((size_t)4 * 1024 * 1024)
#define HELIX_DEFAULT_MIN_HEAP_SIZE ((size_t)32 * 1024 * 1024)
#endif
#define HELIX_MAX_REGION_SHIFT 27U          // 128 MB
#define HELIX_TARGET_REGION_COUNT_SHIFT 11U // 2,048 target regions
// >= 64 initial regions (>= 8 MiB on 128 KiB regions; >= 1 MiB on 16 KiB)
#define HELIX_MIN_INITIAL_REGIONS_SHIFT 6U
// Exception: from 32 MiB of initial heap on, 32 initial regions are enough for
// regions of up to 1 MiB.
#define HELIX_LARGE_INITIAL_REGION_MIN_HEAP ((size_t)32U << 20)
#define HELIX_LARGE_INITIAL_REGION_BYTES ((size_t)1U << 20)

// Thread-local allocation buffers and SATB buffers.
#define HELIX_TLAB_MICRO_MIN_REFILL ((size_t)4 * 1024)
#define HELIX_TLAB_EMBEDDED_MIN_REFILL ((size_t)8 * 1024)
#define HELIX_TLAB_MIN_REFILL ((size_t)16 * 1024)
#define HELIX_TLAB_MAX_REFILL ((size_t)64 * 1024)
#define HELIX_TLAB_SERVER_MAX_REFILL ((size_t)256 * 1024)
// Thread-local allocation buffer (`HelixMutatorThread.rawPtrLab`) for small
// `BoxedPtr` / `CStruct` allocations in dedicated `HELIX_REGION_FLAG_RAW_PTR`
// Young regions: 4 KiB slices (8 x 512B = one 64B cache line of `allocBitmap`,
// or 2 KiB on <= 256 KiB regions) avoid both `r->top` CAS contention and
// cross-core `allocBitmap` false sharing.
#define HELIX_RAW_PTR_LAB_MAX_OBJ_BYTES ((size_t)256U)
#define HELIX_RAW_PTR_LAB_COMPACT_REFILL                                       \
    ((size_t)4U * ((size_t)64U << HELIX_ALLOC_ALIGNMENT_SHIFT))
#define HELIX_RAW_PTR_LAB_REFILL_BYTES                                         \
    ((size_t)8U * ((size_t)64U << HELIX_ALLOC_ALIGNMENT_SHIFT))
// Minimum aligned byte size for routing pointer-free primitive arrays into
// dedicated `HELIX_REGION_FLAG_LEAF` Young regions (`activeYoungLeafPool` +
// `HelixMutatorThread.leafTlab`). Keeps tiny arrays (< 512 B, e.g. short
// String char[]/byte[]) on the 0-call inline mixed-TLAB fast path while
// isolating medium I/O, compression, protobuf, and serialization buffers from
// mixed object TLABs so FFI/stack pinning never poisons mixed Young regions
// with `YOUNG_FULL_SCAN` card walks or Phase-4 Old evacuations.
#define HELIX_YOUNG_LEAF_MIN_BYTES ((size_t)512U)
#define HELIX_PLAB_MIN_SIZE ((size_t)4 * 1024)
#define HELIX_PLAB_SIZE ((size_t)32 * 1024)
#define HELIX_SATB_BUFFER_CAPACITY 256
#define HELIX_OLD_LVB_BUF_CAPACITY 32U
#define HELIX_YOUNG_LVB_BUF_CAPACITY 32U

// Generational promotion policy: baseline promotion age (and compact-heap cap),
// plus dynamic tenuring bounds [1..8] for server heaps (> 32 MB, >= 64 regions)
// to prevent premature promotion of queued Actor/virtual-thread messages.
#define HELIX_PROMOTION_AGE 2
// Young survival (permille) at which objects are promoted on their first copy,
// and the lower one that keeps it that way.
#define HELIX_FILL_ENTER_SURVIVAL_PM 900U
#define HELIX_FILL_STAY_SURVIVAL_PM 850U
#define HELIX_MIN_PROMOTION_AGE 1U
#define HELIX_MAX_PROMOTION_AGE 8U

// Maximum GC workers (including chasing mode burst workers).
#define HELIX_MAX_GC_THREADS 64

// Continuous CPU capacity representation in millicores (1 core = 1000 mCPU)
// so fractional container quotas (e.g. 0.25 vCPU = 250 mCPU) and dynamic
// oversubscription attenuation scale smoothly without ad-hoc integer
// thresholds.
#define HELIX_CPU_MILLI_PER_CORE 1000U
#define HELIX_CPU_MILLI_MIN 50U // 0.05 vCPU liveness floor (prevents div-by-0)
#define HELIX_CPU_MILLI_MAX                                                    \
    ((uint32_t)HELIX_MAX_GC_THREADS * HELIX_CPU_MILLI_PER_CORE)
// Cap oversubscription attenuation at 75% (retaining >= 25% of quota or
// HELIX_CPU_MILLI_MIN) so extreme noisy-neighbor spikes never stall liveness.
#define HELIX_OVERSUB_MAX_PENALTY_PERMILLE 750U
// Ignore <= 20% single-phase CPU-vs-wall variance so quiet personal devices
// experience strictly 0 oversubscription penalty (zero false throttling).
#define HELIX_STARVE_DEADBAND_PERMILLE 200U
// Ignore <= 15% Linux CPU PSI `some` runqueue variance so healthy dedicated
// hosts with brief multi-thread bursts experience strictly 0 CPU PSI penalty.
#define HELIX_CPU_PSI_DEADBAND_PERMILLE 150U
// Live container CPU quota re-probe & oversubscription sampling cadences (ns).
#define HELIX_CPU_QUOTA_REPROBE_INTERVAL_NS 2000000000ULL // 2.0 s
#define HELIX_OVERSUB_PROBE_INTERVAL_NS 50000000ULL       // 50 ms (cpu.stat)
#define HELIX_PROC_STAT_PROBE_INTERVAL_NS 500000000ULL    // 500 ms (/proc/stat)
#define HELIX_PSI_PROBE_INTERVAL_NS 500000000ULL          // 500 ms (Linux PSI)

// Minimum free regions kept reserved for emergency copying/promotion.
#define HELIX_MIN_FREE_RESERVE_REGIONS 2

// Maximum contention-adaptive stripes per shared active region pool
// (power of 2; starts at 1 for ultra-small/embedded heaps and auto-fissions
// 1 -> 2 -> 4 -> 8 -> 16 under multi-core CAS contention as heap scales).
#define HELIX_ACTIVE_REGION_STRIPES 16U

static inline size_t Helix_AlignUp(size_t value, size_t alignment) {
    return (value + alignment - 1) & ~(alignment - 1);
}

// Hide cross-TU Helix runtime helpers from shared-library dynamic symbol
// tables.
#ifndef HELIX_INTERNAL
#if defined(_WIN32)
#define HELIX_INTERNAL
#else
#define HELIX_INTERNAL __attribute__((visibility("hidden")))
#endif
#endif

#endif // HELIX_CONSTANTS_H

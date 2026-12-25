#ifndef HELIX_FREQ_SKETCH_H
#define HELIX_FREQ_SKETCH_H

#include <stdint.h>
#if defined(SCALANATIVE_GC_HELIX)

#include <stdbool.h>
#include <stddef.h>
#if defined(__has_include)
#if __has_include(<string.h>)
#include <string.h>
#define HELIX_FREQ_SKETCH_HAS_STRING_H 1
#endif
#else
#include <string.h>
#define HELIX_FREQ_SKETCH_HAS_STRING_H 1
#endif
#include "HelixSimd.h"

static inline void helixFreqSketchZeroTable(uint8_t *dst, size_t len) {
#if defined(HELIX_FREQ_SKETCH_HAS_STRING_H)
    memset(dst, 0, len);
#else
    for (size_t i = 0U; i < len; i++) {
        dst[i] = 0U;
    }
#endif
}

// =============================================================================
// Helix GC Hardware-SIMD 4-Bit Count-Min Frequency Sketch (Zero-Malloc)
//
// Clean-room C11 implementation of a 4-bit saturating Count-Min Sketch with
// periodic aging, inspired by the TinyLFU / Caffeine FrequencySketch design
// (Apache License, Version 2.0):
//   - Zero heap allocation: embedded directly in `HelixHeap` or policy structs
//     with zero OS-VM or pthread dependencies (32-bit ILP32 & NO_MMU safe).
//     Because structs carry `_Alignas(64)`, any future dynamic allocation MUST
//     use 64B-aligned allocation (not plain `malloc`), and embedding next to
//     concurrently mutated fields on 128B-line hosts (Apple Silicon) should add
//     outer `_Alignas(HELIX_CACHE_LINE_SIZE)`.
//   - Primary `HelixFreqSketch` (`sizeof == 320` = 256B table + 16B metadata +
//     48B alignment pad): 4 x 64B cache-line rows (512 x 4-bit counters =
//     4 independent rows x 128 counters/row; row-striped for minimal false
//     positives across an L1-hot 256B footprint) aged via 4 x
//     `HelixSimd_SketchHalve64B` (< 10 ns on ARM64 NEON / x86_64 AVX2).
//   - Ultra-compact `HelixFreqSketch64` (`sizeof == 128` = 64B table + 16B
//     metadata + 48B alignment pad): 1 x 64B cache-line table (128 x 4-bit
//     counters = 4 independent 16B rows x 32 counters/row) aged via 1 x
//     `HelixSimd_SketchHalve64B` (< 4 ns).
//   - Saturation deadlock-freedom: defaults follow Caffeine's `2.5 * rowWidth`
//     window (`320` for 256B, `80` for 64B; ~16.7% mean counter fill at reset).
//     Per-variant `MAX_SAMPLE_SIZE` (`768` / `192` = `6 * rowWidth`) is
//     strictly `< 8 * rowWidth`: since post-halve counters are `<= 7`, full
//     saturation (`all == 15`) requires at least `(8 * 4 * rowWidth) / 4 =
//     8 * rowWidth` increments, making full-table auto-aging deadlock
//     mathematically impossible for all clamped `sampleSize` values. (A single
//     already-saturated hot key does not advance `size`, matching TinyLFU
//     anti-flooding semantics.)
//   - Threading contract: single-owner / STW / externally synchronized at
//     whole-sketch granularity (e.g., under `gcCycleLock`); NOT internally
//     locked and NOT safe under per-key or per-row locking because adjacent
//     4-bit counters share an 8-bit byte RMW and `Halve` mutates all rows.
//   - Zero-initialized structs (`{0}`) lazily adopt default `sampleSize` on
//     first `Increment` or `Reset`.
// =============================================================================

#define HELIX_FREQ_SKETCH_BLOCKS 4U
#define HELIX_FREQ_SKETCH_BLOCK_BYTES 64U
#define HELIX_FREQ_SKETCH_TABLE_BYTES                                          \
    (HELIX_FREQ_SKETCH_BLOCKS * HELIX_FREQ_SKETCH_BLOCK_BYTES)
#define HELIX_FREQ_SKETCH_ROWS 4U
#define HELIX_FREQ_SKETCH_ROW_COUNTERS 128U
#define HELIX_FREQ_SKETCH_TOTAL_COUNTERS                                       \
    (HELIX_FREQ_SKETCH_ROWS * HELIX_FREQ_SKETCH_ROW_COUNTERS)
#define HELIX_FREQ_SKETCH_MAX_FREQ 15U
#define HELIX_FREQ_SKETCH_MIN_SAMPLE_SIZE 64U
// Caffeine-scaled default: 2.5 * rowWidth = 2.5 * 128 = 320 (16.7% mean fill).
#define HELIX_FREQ_SKETCH_DEFAULT_SAMPLE_SIZE 320U
// Strict deadlock-free ceiling: 6 * rowWidth < 8 * rowWidth (1024).
#define HELIX_FREQ_SKETCH_MAX_SAMPLE_SIZE 768U

#define HELIX_FREQ_SKETCH64_TABLE_BYTES 64U
#define HELIX_FREQ_SKETCH64_ROW_BYTES 16U
#define HELIX_FREQ_SKETCH64_ROW_COUNTERS 32U
#define HELIX_FREQ_SKETCH64_TOTAL_COUNTERS                                     \
    (HELIX_FREQ_SKETCH_ROWS * HELIX_FREQ_SKETCH64_ROW_COUNTERS)
#define HELIX_FREQ_SKETCH64_MIN_SAMPLE_SIZE 32U
// Caffeine-scaled default: 2.5 * rowWidth = 2.5 * 32 = 80 (16.7% mean fill).
#define HELIX_FREQ_SKETCH64_DEFAULT_SAMPLE_SIZE 80U
// Strict deadlock-free ceiling: 6 * rowWidth < 8 * rowWidth (256).
#define HELIX_FREQ_SKETCH64_MAX_SAMPLE_SIZE 192U

typedef struct HelixFreqSketch {
    _Alignas(64) uint8_t table[HELIX_FREQ_SKETCH_TABLE_BYTES];
    uint32_t size;
    uint32_t sampleSize;
    uint64_t halveCount;
} HelixFreqSketch;

typedef struct HelixFreqSketch64 {
    _Alignas(64) uint8_t table[HELIX_FREQ_SKETCH64_TABLE_BYTES];
    uint32_t size;
    uint32_t sampleSize;
    uint64_t halveCount;
} HelixFreqSketch64;

_Static_assert(HELIX_FREQ_SKETCH_TABLE_BYTES == 256U,
               "HelixFreqSketch table must be exactly 4 x 64B cache lines");
_Static_assert(offsetof(HelixFreqSketch, table) == 0U,
               "HelixFreqSketch table must be 64B-aligned at offset 0");
_Static_assert(offsetof(HelixFreqSketch, size) == 256U,
               "HelixFreqSketch metadata must follow 256B table without gap");
_Static_assert(sizeof(HelixFreqSketch) == 320U &&
                   (sizeof(HelixFreqSketch) % 64U) == 0U,
               "HelixFreqSketch must be exactly 320 bytes (5 x 64B lines)");
_Static_assert(
    HELIX_FREQ_SKETCH_MIN_SAMPLE_SIZE <=
            HELIX_FREQ_SKETCH_DEFAULT_SAMPLE_SIZE &&
        HELIX_FREQ_SKETCH_DEFAULT_SAMPLE_SIZE <=
            HELIX_FREQ_SKETCH_MAX_SAMPLE_SIZE &&
        HELIX_FREQ_SKETCH_MAX_SAMPLE_SIZE < 8U * HELIX_FREQ_SKETCH_ROW_COUNTERS,
    "HelixFreqSketch sampleSize bounds must preclude saturation deadlock");

_Static_assert(HELIX_FREQ_SKETCH64_TABLE_BYTES == 64U,
               "HelixFreqSketch64 table must be exactly 1 x 64B cache line");
_Static_assert(offsetof(HelixFreqSketch64, table) == 0U,
               "HelixFreqSketch64 table must be 64B-aligned at offset 0");
_Static_assert(offsetof(HelixFreqSketch64, size) == 64U,
               "HelixFreqSketch64 metadata must follow 64B table without gap");
_Static_assert(sizeof(HelixFreqSketch64) == 128U &&
                   (sizeof(HelixFreqSketch64) % 64U) == 0U,
               "HelixFreqSketch64 must be exactly 128 bytes (2 x 64B lines)");
_Static_assert(
    HELIX_FREQ_SKETCH64_MIN_SAMPLE_SIZE <=
            HELIX_FREQ_SKETCH64_DEFAULT_SAMPLE_SIZE &&
        HELIX_FREQ_SKETCH64_DEFAULT_SAMPLE_SIZE <=
            HELIX_FREQ_SKETCH64_MAX_SAMPLE_SIZE &&
        HELIX_FREQ_SKETCH64_MAX_SAMPLE_SIZE <
            8U * HELIX_FREQ_SKETCH64_ROW_COUNTERS,
    "HelixFreqSketch64 sampleSize bounds must preclude saturation deadlock");

// Three-round unsigned hash-prospector avalanche mixer (defends against
// sequential/aligned region IDs, RTTI IDs, or low-entropy keys).
static inline uint32_t helixFreqSketchSpread(uint32_t x) {
    x ^= x >> 17;
    x *= 0xed5ad4bbU;
    x ^= x >> 11;
    x *= 0xac4c1b51U;
    x ^= x >> 15;
    return x;
}

// Secondary mixing round producing four independent 8-bit row indices.
static inline uint32_t helixFreqSketchRehash(uint32_t x) {
    x *= 0x31848babU;
    x ^= x >> 14;
    return x;
}

static inline uint32_t helixFreqSketchClampSample(uint32_t sampleSize,
                                                  uint32_t minSample,
                                                  uint32_t defaultSample,
                                                  uint32_t maxSample) {
    if (sampleSize == 0U) {
        return defaultSample;
    }
    if (sampleSize < minSample) {
        return minSample;
    }
    if (sampleSize > maxSample) {
        return maxSample;
    }
    return sampleSize;
}

static inline uint32_t helixFreqSketchGetCounter(const uint8_t *row,
                                                 uint32_t counterIdx) {
    uint32_t shift = (counterIdx & 1U) << 2;
    return (uint32_t)((row[counterIdx >> 1] >> shift) & 0x0FU);
}

// Note: two adjacent 4-bit counters share one byte RMW, so callers MUST hold
// whole-sketch synchronization (never per-key or per-row locks).
static inline bool helixFreqSketchIncCounter(uint8_t *row,
                                             uint32_t counterIdx) {
    uint8_t *cell = &row[counterIdx >> 1];
    uint32_t shift = (counterIdx & 1U) << 2;
    uint32_t val = (uint32_t)((*cell >> shift) & 0x0FU);
    if (val < HELIX_FREQ_SKETCH_MAX_FREQ) {
        *cell = (uint8_t)(*cell + (uint8_t)(1U << shift));
        return true;
    }
    return false;
}

// =============================================================================
// Primary Sketch (`sizeof == 320`, 4 x 64B = 512 x 4-bit counters, 4 rows x128)
// =============================================================================

static inline void HelixFreqSketch_Init(HelixFreqSketch *sketch,
                                        uint32_t sampleSize) {
    if (sketch == NULL) {
        return;
    }
    helixFreqSketchZeroTable(sketch->table, sizeof(sketch->table));
    sketch->size = 0U;
    sketch->sampleSize = helixFreqSketchClampSample(
        sampleSize, HELIX_FREQ_SKETCH_MIN_SAMPLE_SIZE,
        HELIX_FREQ_SKETCH_DEFAULT_SAMPLE_SIZE,
        HELIX_FREQ_SKETCH_MAX_SAMPLE_SIZE);
    sketch->halveCount = 0ULL;
}

static inline void HelixFreqSketch_Reset(HelixFreqSketch *sketch) {
    if (sketch == NULL) {
        return;
    }
    helixFreqSketchZeroTable(sketch->table, sizeof(sketch->table));
    sketch->size = 0U;
    sketch->sampleSize = helixFreqSketchClampSample(
        sketch->sampleSize, HELIX_FREQ_SKETCH_MIN_SAMPLE_SIZE,
        HELIX_FREQ_SKETCH_DEFAULT_SAMPLE_SIZE,
        HELIX_FREQ_SKETCH_MAX_SAMPLE_SIZE);
    sketch->halveCount = 0ULL;
}

// Halves all 512 counters in-place via 4 x `HelixSimd_SketchHalve64B`, applies
// depth-4 normalized underflow-safe aging `size = max(0, (size - (odd >> 2)) >>
// 1)`, and returns the exact total odd-nibble count across all 4 blocks
// (range [0..512]).
static inline uint32_t HelixFreqSketch_Halve(HelixFreqSketch *sketch) {
    if (sketch == NULL) {
        return 0U;
    }
    uint32_t oddCount = 0U;
    oddCount += HelixSimd_SketchHalve64B(sketch->table + 0U);
    oddCount += HelixSimd_SketchHalve64B(sketch->table + 64U);
    oddCount += HelixSimd_SketchHalve64B(sketch->table + 128U);
    oddCount += HelixSimd_SketchHalve64B(sketch->table + 192U);
    // Depth-4 Count-Min Sketch increments up to 4 counters per sampled event,
    // so `oddCount >> 2` is the depth-normalized odd-sample adjustment.
    uint32_t oddSamples = oddCount >> 2;
    sketch->size =
        (sketch->size > oddSamples) ? ((sketch->size - oddSamples) >> 1) : 0U;
    sketch->halveCount++;
    return oddCount;
}

// Increments the 4 row counters for `key` (saturating at 15). When at least
// one counter incremented, advances `size` and triggers `HelixFreqSketch_Halve`
// upon reaching `sampleSize`. Supports zero-initialized structs (`{0}`).
static inline void HelixFreqSketch_Increment(HelixFreqSketch *sketch,
                                             uint32_t key) {
    if (sketch == NULL) {
        return;
    }
    if (sketch->sampleSize < HELIX_FREQ_SKETCH_MIN_SAMPLE_SIZE ||
        sketch->sampleSize > HELIX_FREQ_SKETCH_MAX_SAMPLE_SIZE) {
        sketch->sampleSize = helixFreqSketchClampSample(
            sketch->sampleSize, HELIX_FREQ_SKETCH_MIN_SAMPLE_SIZE,
            HELIX_FREQ_SKETCH_DEFAULT_SAMPLE_SIZE,
            HELIX_FREQ_SKETCH_MAX_SAMPLE_SIZE);
    }
    uint32_t r = helixFreqSketchRehash(helixFreqSketchSpread(key));
    uint32_t idx0 = r & 127U;
    uint32_t idx1 = (r >> 8) & 127U;
    uint32_t idx2 = (r >> 16) & 127U;
    uint32_t idx3 = (r >> 24) & 127U;

    bool a0 = helixFreqSketchIncCounter(sketch->table + 0U, idx0);
    bool a1 = helixFreqSketchIncCounter(sketch->table + 64U, idx1);
    bool a2 = helixFreqSketchIncCounter(sketch->table + 128U, idx2);
    bool a3 = helixFreqSketchIncCounter(sketch->table + 192U, idx3);

    if (a0 || a1 || a2 || a3) {
        if (sketch->size >= sketch->sampleSize - 1U) {
            sketch->size = sketch->sampleSize;
            (void)HelixFreqSketch_Halve(sketch);
        } else {
            sketch->size++;
        }
    }
}

static inline uint32_t HelixFreqSketch_Frequency(const HelixFreqSketch *sketch,
                                                 uint32_t key) {
    if (sketch == NULL) {
        return 0U;
    }
    uint32_t r = helixFreqSketchRehash(helixFreqSketchSpread(key));
    uint32_t c0 = helixFreqSketchGetCounter(sketch->table + 0U, r & 127U);
    uint32_t c1 =
        helixFreqSketchGetCounter(sketch->table + 64U, (r >> 8) & 127U);
    uint32_t c2 =
        helixFreqSketchGetCounter(sketch->table + 128U, (r >> 16) & 127U);
    uint32_t c3 =
        helixFreqSketchGetCounter(sketch->table + 192U, (r >> 24) & 127U);
    uint32_t m01 = (c0 < c1) ? c0 : c1;
    uint32_t m23 = (c2 < c3) ? c2 : c3;
    return (m01 < m23) ? m01 : m23;
}

static inline uint32_t HelixFreqSketch_Size(const HelixFreqSketch *sketch) {
    return (sketch != NULL) ? sketch->size : 0U;
}

static inline uint32_t
HelixFreqSketch_SampleSize(const HelixFreqSketch *sketch) {
    return (sketch != NULL) ? sketch->sampleSize : 0U;
}

static inline uint64_t
HelixFreqSketch_HalveCount(const HelixFreqSketch *sketch) {
    return (sketch != NULL) ? sketch->halveCount : 0ULL;
}

// =============================================================================
// Single-Cache-Line Table Sketch (`sizeof == 128`, 1 x 64B = 128 counters)
// =============================================================================

static inline void HelixFreqSketch64_Init(HelixFreqSketch64 *sketch,
                                          uint32_t sampleSize) {
    if (sketch == NULL) {
        return;
    }
    helixFreqSketchZeroTable(sketch->table, sizeof(sketch->table));
    sketch->size = 0U;
    sketch->sampleSize = helixFreqSketchClampSample(
        sampleSize, HELIX_FREQ_SKETCH64_MIN_SAMPLE_SIZE,
        HELIX_FREQ_SKETCH64_DEFAULT_SAMPLE_SIZE,
        HELIX_FREQ_SKETCH64_MAX_SAMPLE_SIZE);
    sketch->halveCount = 0ULL;
}

static inline void HelixFreqSketch64_Reset(HelixFreqSketch64 *sketch) {
    if (sketch == NULL) {
        return;
    }
    helixFreqSketchZeroTable(sketch->table, sizeof(sketch->table));
    sketch->size = 0U;
    sketch->sampleSize = helixFreqSketchClampSample(
        sketch->sampleSize, HELIX_FREQ_SKETCH64_MIN_SAMPLE_SIZE,
        HELIX_FREQ_SKETCH64_DEFAULT_SAMPLE_SIZE,
        HELIX_FREQ_SKETCH64_MAX_SAMPLE_SIZE);
    sketch->halveCount = 0ULL;
}

static inline uint32_t HelixFreqSketch64_Halve(HelixFreqSketch64 *sketch) {
    if (sketch == NULL) {
        return 0U;
    }
    uint32_t oddCount = HelixSimd_SketchHalve64B(sketch->table);
    uint32_t oddSamples = oddCount >> 2;
    sketch->size =
        (sketch->size > oddSamples) ? ((sketch->size - oddSamples) >> 1) : 0U;
    sketch->halveCount++;
    return oddCount;
}

static inline void HelixFreqSketch64_Increment(HelixFreqSketch64 *sketch,
                                               uint32_t key) {
    if (sketch == NULL) {
        return;
    }
    if (sketch->sampleSize < HELIX_FREQ_SKETCH64_MIN_SAMPLE_SIZE ||
        sketch->sampleSize > HELIX_FREQ_SKETCH64_MAX_SAMPLE_SIZE) {
        sketch->sampleSize = helixFreqSketchClampSample(
            sketch->sampleSize, HELIX_FREQ_SKETCH64_MIN_SAMPLE_SIZE,
            HELIX_FREQ_SKETCH64_DEFAULT_SAMPLE_SIZE,
            HELIX_FREQ_SKETCH64_MAX_SAMPLE_SIZE);
    }
    uint32_t r = helixFreqSketchRehash(helixFreqSketchSpread(key));
    uint32_t idx0 = r & 31U;
    uint32_t idx1 = (r >> 8) & 31U;
    uint32_t idx2 = (r >> 16) & 31U;
    uint32_t idx3 = (r >> 24) & 31U;

    bool a0 = helixFreqSketchIncCounter(sketch->table + 0U, idx0);
    bool a1 = helixFreqSketchIncCounter(sketch->table + 16U, idx1);
    bool a2 = helixFreqSketchIncCounter(sketch->table + 32U, idx2);
    bool a3 = helixFreqSketchIncCounter(sketch->table + 48U, idx3);

    if (a0 || a1 || a2 || a3) {
        if (sketch->size >= sketch->sampleSize - 1U) {
            sketch->size = sketch->sampleSize;
            (void)HelixFreqSketch64_Halve(sketch);
        } else {
            sketch->size++;
        }
    }
}

static inline uint32_t
HelixFreqSketch64_Frequency(const HelixFreqSketch64 *sketch, uint32_t key) {
    if (sketch == NULL) {
        return 0U;
    }
    uint32_t r = helixFreqSketchRehash(helixFreqSketchSpread(key));
    uint32_t c0 = helixFreqSketchGetCounter(sketch->table + 0U, r & 31U);
    uint32_t c1 =
        helixFreqSketchGetCounter(sketch->table + 16U, (r >> 8) & 31U);
    uint32_t c2 =
        helixFreqSketchGetCounter(sketch->table + 32U, (r >> 16) & 31U);
    uint32_t c3 =
        helixFreqSketchGetCounter(sketch->table + 48U, (r >> 24) & 31U);
    uint32_t m01 = (c0 < c1) ? c0 : c1;
    uint32_t m23 = (c2 < c3) ? c2 : c3;
    return (m01 < m23) ? m01 : m23;
}

static inline uint32_t HelixFreqSketch64_Size(const HelixFreqSketch64 *sketch) {
    return (sketch != NULL) ? sketch->size : 0U;
}

static inline uint32_t
HelixFreqSketch64_SampleSize(const HelixFreqSketch64 *sketch) {
    return (sketch != NULL) ? sketch->sampleSize : 0U;
}

static inline uint64_t
HelixFreqSketch64_HalveCount(const HelixFreqSketch64 *sketch) {
    return (sketch != NULL) ? sketch->halveCount : 0ULL;
}

#endif // SCALANATIVE_GC_HELIX
#endif // HELIX_FREQ_SKETCH_H

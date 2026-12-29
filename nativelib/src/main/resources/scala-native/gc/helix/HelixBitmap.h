#ifndef HELIX_BITMAP_H
#define HELIX_BITMAP_H

#include <stdatomic.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>
#include "HelixConstants.h"
#include "HelixSimd.h"

// Lock-free atomic 64-bit word bitmap supporting:
// - 1 bit per 8-byte granule (live_bitmap, alloc_bitmap, pin_bitmap)
// - 1 bit per 512-byte card (group_rset bitmaps)
typedef struct HelixBitmap {
    _Atomic(uint64_t) *words;
    size_t wordCount;
    size_t bitCount;
} HelixBitmap;

static inline size_t HelixBitmap_RequiredBytes(size_t bitCount) {
    size_t words = (bitCount + 63) / 64;
    return words * sizeof(uint64_t);
}

static inline void HelixBitmap_Init(HelixBitmap *bm, void *memory,
                                    size_t bitCount) {
    bm->words = (_Atomic(uint64_t) *)memory;
    bm->bitCount = bitCount;
    bm->wordCount = (bitCount + 63) / 64;
}

// Clear an aligned range of bits [startBit, endBit). Both must be multiples
// of 64. Uses 64B SIMD/SWAR read-before-write zeroing on production builds so
// clean demand-zero pages and MESI Shared cache lines never incur minor page
// faults or RFO writeback traffic.
static inline void
HelixBitmap_ClearAlignedRange(HelixBitmap *bm, size_t startBit, size_t endBit) {
    if (bm->words == NULL) {
        return;
    }
    size_t startWord = startBit >> 6;
    size_t endWord = endBit >> 6;
    if (endWord > bm->wordCount) {
        endWord = bm->wordCount;
    }
    if (startWord < endWord) {
#if defined(__CPROVER__)
        memset((void *)(bm->words + startWord), 0,
               (endWord - startWord) * sizeof(uint64_t));
#elif defined(HELIX_SIMD_ATOMIC_FALLBACK)
        for (size_t w = startWord; w < endWord; w++) {
            if (atomic_load_explicit(&bm->words[w], memory_order_relaxed) !=
                0ULL) {
                atomic_store_explicit(&bm->words[w], 0ULL,
                                      memory_order_relaxed);
            }
        }
#else
        HelixSimd_ClearIfDirtyRange((void *)(bm->words + startWord),
                                    (endWord - startWord) * sizeof(uint64_t));
#endif
    }
}

static inline void HelixBitmap_ClearAll(HelixBitmap *bm) {
    if (bm->words != NULL && bm->wordCount > 0) {
        HelixBitmap_ClearAlignedRange(bm, 0U, bm->wordCount << 6);
    }
}

// Atomically set bit; returns true if this thread flipped 0 -> 1.
static inline bool HelixBitmap_SetAtomic(HelixBitmap *bm, size_t bit) {
    size_t wordIdx = bit >> 6;
    uint64_t mask = 1ULL << (bit & 63);
    // Fast pre-check avoids write cache-line bouncing on already-marked bits.
    uint64_t cur =
        atomic_load_explicit(&bm->words[wordIdx], memory_order_relaxed);
    if ((cur & mask) != 0) {
        return false;
    }
    uint64_t prev = atomic_fetch_or_explicit(&bm->words[wordIdx], mask,
                                             memory_order_acq_rel);
    return (prev & mask) == 0;
}

// Seq-cst variant for Green Tea page-centric Old marking: pairs with
// seq_cst loads/stores of spanQueueState to satisfy the Dekker lock-free
// handoff without an explicit dmb fence on ARM64 producers (ldsetal + ldarb).
static inline bool HelixBitmap_SetAtomicSeqCst(HelixBitmap *bm, size_t bit) {
    size_t wordIdx = bit >> 6;
    uint64_t mask = 1ULL << (bit & 63);
    uint64_t cur =
        atomic_load_explicit(&bm->words[wordIdx], memory_order_relaxed);
    if ((cur & mask) != 0) {
        return false;
    }
    uint64_t prev = atomic_fetch_or_explicit(&bm->words[wordIdx], mask,
                                             memory_order_seq_cst);
    return (prev & mask) == 0;
}

// Fast lock-free publish for thread-exclusive 512B-aligned TLAB slices:
// each 64-bit bitmap word covers 512B (64 x 8B granules), so no two mutators
// share a word. No concurrent GC thread scans active mutator TLABs (all active
// TLABs are retired at STW before Young CSet / Old Mark / Old Group Phase 4b
// scanning, and post-TAMS regions are skipped by concurrent marking/updating),
// so relaxed store ordering is sound and avoids per-object ARM64 stlr fences.
static inline void HelixBitmap_SetExclusiveRelaxed(HelixBitmap *bm,
                                                   size_t bit) {
    size_t wordIdx = bit >> 6;
    uint64_t mask = 1ULL << (bit & 63U);
    atomic_fetch_or_explicit(&bm->words[wordIdx], mask, memory_order_relaxed);
}

static inline void HelixBitmap_SetExclusiveRelease(HelixBitmap *bm,
                                                   size_t bit) {
    size_t wordIdx = bit >> 6;
    uint64_t mask = 1ULL << (bit & 63U);
    atomic_fetch_or_explicit(&bm->words[wordIdx], mask, memory_order_release);
}

static inline void HelixBitmap_SetNonAtomic(HelixBitmap *bm, size_t bit) {
    size_t wordIdx = bit >> 6;
    uint64_t mask = 1ULL << (bit & 63);
    uint64_t cur =
        atomic_load_explicit(&bm->words[wordIdx], memory_order_relaxed);
    atomic_store_explicit(&bm->words[wordIdx], cur | mask,
                          memory_order_relaxed);
}

static inline void HelixBitmap_ClearBitAtomic(HelixBitmap *bm, size_t bit) {
    size_t wordIdx = bit >> 6;
    uint64_t mask = ~(1ULL << (bit & 63));
    atomic_fetch_and_explicit(&bm->words[wordIdx], mask, memory_order_release);
}

static inline bool HelixBitmap_Test(const HelixBitmap *bm, size_t bit) {
    size_t wordIdx = bit >> 6;
    uint64_t mask = 1ULL << (bit & 63);
    return (atomic_load_explicit(&bm->words[wordIdx], memory_order_acquire) &
            mask) != 0;
}

static inline bool HelixBitmap_TestRelaxed(const HelixBitmap *bm, size_t bit) {
    size_t wordIdx = bit >> 6;
    uint64_t mask = 1ULL << (bit & 63);
    return (atomic_load_explicit(&bm->words[wordIdx], memory_order_relaxed) &
            mask) != 0;
}

// Find the highest set bit <= startBit within [minBit, startBit].
// Returns true and writes *outBit if found; false otherwise.
static inline bool HelixBitmap_FindPrevSet(const HelixBitmap *bm, size_t minBit,
                                           size_t startBit, size_t *outBit) {
    if (startBit >= bm->bitCount) {
        if (bm->bitCount == 0)
            return false;
        startBit = bm->bitCount - 1;
    }
    if (startBit < minBit) {
        return false;
    }

    size_t minWord = minBit >> 6;
    size_t wordIdx = startBit >> 6;
    unsigned bitInWord = (unsigned)(startBit & 63);
    uint64_t mask =
        (bitInWord == 63) ? ~0ULL : ((1ULL << (bitInWord + 1)) - 1ULL);

    while (true) {
        // Skip interior all-zero 64B cache lines (8 words = 512 granules = 4
        // KiB) in one NEON/AVX2/SSE2 check (or C11 relaxed atomic scalar loop
        // under HELIX_SIMD_TSAN); every non-zero hit still performs an exact
        // `memory_order_acquire` 64-bit word load below.
        if (mask == ~0ULL) {
            while (wordIdx >= minWord + 8U &&
                   HelixSimd_IsZeroWords8(&bm->words[wordIdx - 7U])) {
                wordIdx -= 8U;
            }
        }
        uint64_t w =
            atomic_load_explicit(&bm->words[wordIdx], memory_order_acquire) &
            mask;
        if (wordIdx == minWord && (minBit & 63) != 0) {
            w &= (~0ULL << (minBit & 63));
        }
        if (w != 0) {
            unsigned highest = 63U - (unsigned)__builtin_clzll(w);
            *outBit = (wordIdx << 6) + highest;
            return true;
        }
        if (wordIdx == minWord) {
            return false;
        }
        wordIdx--;
        mask = ~0ULL;
    }
}

// Find the lowest set bit >= startBit within [startBit, endBit).
// Returns true and writes *outBit if found; false otherwise.
static inline bool HelixBitmap_FindNextSet(const HelixBitmap *bm,
                                           size_t startBit, size_t endBit,
                                           size_t *outBit) {
    if (endBit > bm->bitCount) {
        endBit = bm->bitCount;
    }
    if (startBit >= endBit) {
        return false;
    }

    size_t wordIdx = startBit >> 6;
    size_t lastWord = (endBit - 1) >> 6;
    unsigned startInWord = (unsigned)(startBit & 63);
    uint64_t mask = ~0ULL << startInWord;

    while (wordIdx <= lastWord) {
        // Skip interior all-zero 64B cache lines (8 words = 512 granules = 4
        // KiB) in one NEON/AVX2/SSE2 check (or C11 relaxed atomic scalar loop
        // under HELIX_SIMD_TSAN); every non-zero hit still performs an exact
        // `memory_order_acquire` 64-bit word load below.
        if (mask == ~0ULL) {
            while (wordIdx + 8U <= lastWord &&
                   HelixSimd_IsZeroWords8(&bm->words[wordIdx])) {
                wordIdx += 8U;
            }
        }
        uint64_t w =
            atomic_load_explicit(&bm->words[wordIdx], memory_order_acquire) &
            mask;
        if (wordIdx == lastWord && (endBit & 63) != 0) {
            w &= ((1ULL << (endBit & 63)) - 1ULL);
        }
        if (w != 0) {
            unsigned lowest = (unsigned)__builtin_ctzll(w);
            *outBit = (wordIdx << 6) + lowest;
            return true;
        }
        wordIdx++;
        mask = ~0ULL;
    }
    return false;
}

#endif // HELIX_BITMAP_H

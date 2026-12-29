#ifndef HELIX_SWAR_H
#define HELIX_SWAR_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#if defined(_MSC_VER) && !defined(__clang__)
#include <string.h>
#elif defined(__has_include)
#if __has_include(<string.h>)
#include <string.h>
#endif
#else
#include <string.h>
#endif

#if defined(_MSC_VER)
#include <intrin.h>
#if defined(_M_X64) || defined(_M_AMD64)
#include <xmmintrin.h>
#endif
#endif

// =============================================================================
// Portable Hardware Bit-Manipulation, SWAR (SIMD Within A Register) & Prefetch
// Helpers for Helix GC.
//
// Kept header-only (`static inline`) so hot loops hoist loop-invariant vectors,
// emit single hardware instructions (ARM64 rbit+clz/cnt/prfm, x86_64
// tzcnt/lzcnt/popcnt/blsr/prefetchnta), and pay zero function-call overhead.
// =============================================================================

#if defined(__SANITIZE_ADDRESS__)
#define HELIX_ASAN_ACTIVE 1
#elif defined(__has_feature)
#if __has_feature(address_sanitizer)
#define HELIX_ASAN_ACTIVE 1
#endif
#endif

// Inline fixed-size unaligned copy helper for ordinary (non-redzone) memory:
// uses `__builtin_memcpy` on GCC/Clang and standard `memcpy` on MSVC. Note that
// under AddressSanitizer, Clang can still lower `__builtin_memcpy` inside
// `NO_SANITIZE` functions to an intercepted `__asan_memcpy` call, so
// `NO_SANITIZE` conservative stack/root/frame scanners must use
// `HELIX_NOSAN_LOAD_WORDS` / `HELIX_NOSAN_COPY_BYTES` below.
#if defined(_MSC_VER) && !defined(__clang__)
#define HELIX_SWAR_MEMCPY(dst, src, sz) memcpy((dst), (src), (sz))
#else
#define HELIX_SWAR_MEMCPY(dst, src, sz) __builtin_memcpy((dst), (src), (sz))
#endif

#ifdef HELIX_ASAN_ACTIVE
#define HELIX_NOSAN_COPY_BYTES(dstPtr, srcPtr, byteLen)                        \
    do {                                                                       \
        const volatile uint8_t *_helixNosanSrc =                               \
            (const volatile uint8_t *)(const void *)(srcPtr);                  \
        uint8_t *_helixNosanDst = (uint8_t *)(void *)(dstPtr);                 \
        const size_t _helixNosanLen = (size_t)(byteLen);                       \
        for (size_t _helixNosanIdx = 0U; _helixNosanIdx < _helixNosanLen;      \
             _helixNosanIdx++) {                                               \
            _helixNosanDst[_helixNosanIdx] = _helixNosanSrc[_helixNosanIdx];   \
        }                                                                      \
    } while (0)

#define HELIX_NOSAN_LOAD_WORDS(dstWords, srcPtr, wordCount)                    \
    do {                                                                       \
        const void *_helixNosanRaw = (const void *)(srcPtr);                   \
        uintptr_t *_helixNosanOut = (uintptr_t *)(void *)(dstWords);           \
        const size_t _helixNosanCnt = (size_t)(wordCount);                     \
        if (((uintptr_t)_helixNosanRaw & (_Alignof(uintptr_t) - 1U)) == 0U) {  \
            const volatile uintptr_t *_helixNosanW =                           \
                (const volatile uintptr_t *)_helixNosanRaw;                    \
            for (size_t _helixNosanI = 0U; _helixNosanI < _helixNosanCnt;      \
                 _helixNosanI++) {                                             \
                _helixNosanOut[_helixNosanI] = _helixNosanW[_helixNosanI];     \
            }                                                                  \
        } else {                                                               \
            HELIX_NOSAN_COPY_BYTES(_helixNosanOut, _helixNosanRaw,             \
                                   _helixNosanCnt * sizeof(uintptr_t));        \
        }                                                                      \
    } while (0)
#else
#define HELIX_NOSAN_COPY_BYTES(dstPtr, srcPtr, byteLen)                        \
    HELIX_SWAR_MEMCPY((dstPtr), (srcPtr), (byteLen))
#define HELIX_NOSAN_LOAD_WORDS(dstWords, srcPtr, wordCount)                    \
    HELIX_SWAR_MEMCPY((dstWords), (srcPtr),                                    \
                      (size_t)(wordCount) * sizeof(uintptr_t))
#endif

// Count trailing zeros of a non-zero 32-bit integer (ARM64 rbit+clz / x86
// tzcnt/bsf).
static inline unsigned HelixSwar_Ctz32(uint32_t x) {
#if defined(_MSC_VER) && !defined(__clang__)
    unsigned long idx = 0;
    _BitScanForward(&idx, x);
    return (unsigned)idx;
#else
    return (unsigned)__builtin_ctz(x);
#endif
}

// Count trailing zeros of a non-zero 64-bit integer (ARM64 rbit+clz / x86
// tzcnt/bsf).
static inline unsigned HelixSwar_Ctz64(uint64_t x) {
#if defined(_MSC_VER) && !defined(__clang__)
#if defined(_M_X64) || defined(_M_AMD64) || defined(_M_ARM64)
    unsigned long idx = 0;
    _BitScanForward64(&idx, x);
    return (unsigned)idx;
#else
    unsigned long idx = 0;
    uint32_t lo = (uint32_t)x;
    if (lo != 0U) {
        _BitScanForward(&idx, lo);
        return (unsigned)idx;
    }
    _BitScanForward(&idx, (uint32_t)(x >> 32));
    return 32U + (unsigned)idx;
#endif
#else
    return (unsigned)__builtin_ctzll(x);
#endif
}

// Count leading zeros of a non-zero 64-bit integer (ARM64 clz / x86 lzcnt/bsr).
static inline unsigned HelixSwar_Clz64(uint64_t x) {
#if defined(_MSC_VER) && !defined(__clang__)
#if defined(_M_X64) || defined(_M_AMD64) || defined(_M_ARM64)
    unsigned long idx = 0;
    _BitScanReverse64(&idx, x);
    return 63U - (unsigned)idx;
#else
    unsigned long idx = 0;
    uint32_t hi = (uint32_t)(x >> 32);
    if (hi != 0U) {
        _BitScanReverse(&idx, hi);
        return 31U - (unsigned)idx;
    }
    _BitScanReverse(&idx, (uint32_t)x);
    return 63U - (unsigned)idx;
#endif
#else
    return (unsigned)__builtin_clzll(x);
#endif
}

// Population count of a 64-bit word (ARM64 cnt / x86 popcnt).
static inline uint32_t HelixSwar_Popcount64(uint64_t x) {
#if defined(_MSC_VER) && !defined(__clang__)
#if defined(_M_X64) || defined(_M_AMD64)
    return (uint32_t)__popcnt64(x);
#elif defined(_M_ARM64)
    return (uint32_t)_CountOneBits64(x);
#else
    x -= (x >> 1) & 0x5555555555555555ULL;
    x = (x & 0x3333333333333333ULL) + ((x >> 2) & 0x3333333333333333ULL);
    x = (x + (x >> 4)) & 0x0F0F0F0F0F0F0F0FULL;
    return (uint32_t)((x * 0x0101010101010101ULL) >> 56);
#endif
#else
    return (uint32_t)__builtin_popcountll(x);
#endif
}

// Clear lowest set bit (`x & (x - 1)` -> single x86 BMI1 `blsr` instruction).
static inline uint32_t HelixSwar_ClearLowestBit32(uint32_t x) {
    return x & (x - 1U);
}

static inline uint64_t HelixSwar_ClearLowestBit64(uint64_t x) {
    return x & (x - 1ULL);
}

// SWAR: return the byte index [0..7] of the first non-zero byte in a non-zero
// 64-bit word loaded from memory (O(1) via ctzll/clzll, zero byte-loop).
static inline size_t HelixSwar_FirstNonZeroByte64(uint64_t w) {
#if defined(__BYTE_ORDER__) && (__BYTE_ORDER__ == __ORDER_BIG_ENDIAN__)
    return (size_t)(HelixSwar_Clz64(w) >> 3);
#else
    return (size_t)(HelixSwar_Ctz64(w) >> 3);
#endif
}

// Strict-aliasing-safe, endian-normalized 64-bit little-endian load/store:
//   - Little-endian Clang/GCC/MSVC: lowers to a single unaligned 64-bit
//     `mov`/`ldr`/`str`.
//   - Big-endian & CBMC (`__CPROVER__`): packs/unpacks bytes `0..7` into bits
//     `[8k..8k+7]` without taking `&w` stack addresses (staying well inside
//     CBMC's default `--object-bits 8` budget while checking all 8 bounds).
static inline uint64_t HelixSwar_LoadLE64(const uint8_t *p) {
#if defined(__CPROVER__) ||                                                    \
    (defined(__BYTE_ORDER__) && (__BYTE_ORDER__ == __ORDER_BIG_ENDIAN__))
    return (uint64_t)p[0] | ((uint64_t)p[1] << 8U) | ((uint64_t)p[2] << 16U) |
           ((uint64_t)p[3] << 24U) | ((uint64_t)p[4] << 32U) |
           ((uint64_t)p[5] << 40U) | ((uint64_t)p[6] << 48U) |
           ((uint64_t)p[7] << 56U);
#else
    uint64_t w;
    HELIX_SWAR_MEMCPY(&w, p, sizeof(uint64_t));
    return w;
#endif
}

static inline void HelixSwar_StoreLE64(uint8_t *p, uint64_t w) {
#if defined(__CPROVER__) ||                                                    \
    (defined(__BYTE_ORDER__) && (__BYTE_ORDER__ == __ORDER_BIG_ENDIAN__))
    p[0] = (uint8_t)w;
    p[1] = (uint8_t)(w >> 8U);
    p[2] = (uint8_t)(w >> 16U);
    p[3] = (uint8_t)(w >> 24U);
    p[4] = (uint8_t)(w >> 32U);
    p[5] = (uint8_t)(w >> 40U);
    p[6] = (uint8_t)(w >> 48U);
    p[7] = (uint8_t)(w >> 56U);
#else
    HELIX_SWAR_MEMCPY(p, &w, sizeof(uint64_t));
#endif
}

// Carry-free 64-bit SWAR byte-MSB packer (equivalent to x86 `pmovmskb` on 8
// bytes): given `hiBits` with `(hiBits & ~0x8080808080808080ULL) == 0ULL`,
// packs bit `8*k + 7` (`k in 0..7`) into bit `k` of the returned `uint8_t`.
// Zero-carry invariant: `0x0002040810204081ULL == sum_{j=0..7} 2^{7j}`, and
// since `gcd(8, 7) == 1`, all 64 partial-product exponents `(8i + 7) + 7j` for
// `i, j in 0..7` are pairwise distinct, placing `[b_0..b_7]` into bits 56..63.
static inline uint8_t HelixSwar_PackHighBits64(uint64_t hiBits) {
    return (uint8_t)((hiBits * 0x0002040810204081ULL) >> 56U);
}

// Carry-free 64-bit SWAR non-zero byte bitmask: bit `k` (`0..7`) is 1 iff byte
// `k` (bits `[8k..8k+7]`) of `w` is non-zero (`!= 0x00`).
static inline uint8_t HelixSwar_ByteNonZeroMask64(uint64_t w) {
    if (w == 0ULL) {
        return 0U;
    }
    const uint64_t kLo7 = 0x7F7F7F7F7F7F7F7FULL;
    const uint64_t kHi1 = 0x8080808080808080ULL;
    uint64_t nzHi = (((w & kLo7) + kLo7) | w) & kHi1;
    return HelixSwar_PackHighBits64(nzHi);
}

// Carry-free 64-bit SWAR byte `== 0x01` (`HELIX_CARD_DIRTY`) bitmask: bit `k`
// (`0..7`) is 1 iff byte `k` (bits `[8k..8k+7]`) of `w` equals `0x01`.
// Distinguishes `HELIX_CARD_DIRTY (1)` from `HELIX_CARD_CLEAN (0)`,
// `HELIX_CARD_YOUNG_ONLY (2)`, and all high-bit byte values (`0x80..0xFF`).
static inline uint8_t HelixSwar_ByteEq1Mask64(uint64_t w) {
    if (w == 0ULL) {
        return 0U;
    }
    const uint64_t kOnes = 0x0101010101010101ULL;
    const uint64_t kLo7 = 0x7F7F7F7F7F7F7F7FULL;
    const uint64_t kHi1 = 0x8080808080808080ULL;
    uint64_t x = w ^ kOnes;
    uint64_t neq1Hi = (((x & kLo7) + kLo7) | x) & kHi1;
    return HelixSwar_PackHighBits64(neq1Hi ^ kHi1);
}

// Streaming non-temporal read prefetch (ARM64 `prfm pldl1strm` / x86
// `prefetchnta`): hides DRAM/LLC latency during linear stack & specialObjects
// scans without polluting L1/L2 mutator working sets.
static inline void HelixSwar_PrefetchReadNT(const void *ptr) {
#if defined(_MSC_VER) && !defined(__clang__)
#if defined(_M_X64) || defined(_M_AMD64)
    _mm_prefetch((const char *)ptr, _MM_HINT_NTA);
#else
    (void)ptr;
#endif
#else
    __builtin_prefetch(ptr, 0, 0);
#endif
}

// Temporal L1 read prefetch (ARM64 `prfm pldl1keep` / x86 `prefetcht0`).
static inline void HelixSwar_PrefetchReadL1(const void *ptr) {
#if defined(_MSC_VER) && !defined(__clang__)
#if defined(_M_X64) || defined(_M_AMD64)
    _mm_prefetch((const char *)ptr, _MM_HINT_T0);
#else
    (void)ptr;
#endif
#else
    __builtin_prefetch(ptr, 0, 3);
#endif
}

// Temporal L1 write prefetch (ARM64 `prfm pstl1keep` / x86 `prefetchw` where
// the target has it).
static inline void HelixSwar_PrefetchWriteL1(const void *ptr) {
#if defined(_MSC_VER) && !defined(__clang__)
    HelixSwar_PrefetchReadL1(ptr);
#else
    __builtin_prefetch(ptr, 1, 3);
#endif
}

// Branchless 4-wide / 8-wide scalar SWAR range filters (used on platforms
// without 64-bit SIMD compares and under TSan).
static inline uint32_t HelixSwar_InHeapMask4(const uintptr_t vals[4],
                                             uintptr_t heapBase,
                                             size_t heapSize) {
    return ((uint32_t)((vals[0] - heapBase) < heapSize)) |
           ((uint32_t)((vals[1] - heapBase) < heapSize) << 1) |
           ((uint32_t)((vals[2] - heapBase) < heapSize) << 2) |
           ((uint32_t)((vals[3] - heapBase) < heapSize) << 3);
}

static inline uint32_t HelixSwar_InHeapMask8(const uintptr_t vals[8],
                                             uintptr_t heapBase,
                                             size_t heapSize) {
    return ((uint32_t)((vals[0] - heapBase) < heapSize)) |
           ((uint32_t)((vals[1] - heapBase) < heapSize) << 1) |
           ((uint32_t)((vals[2] - heapBase) < heapSize) << 2) |
           ((uint32_t)((vals[3] - heapBase) < heapSize) << 3) |
           ((uint32_t)((vals[4] - heapBase) < heapSize) << 4) |
           ((uint32_t)((vals[5] - heapBase) < heapSize) << 5) |
           ((uint32_t)((vals[6] - heapBase) < heapSize) << 6) |
           ((uint32_t)((vals[7] - heapBase) < heapSize) << 7);
}

// =============================================================================
// O(1) 64-Bit SWAR 4-Aligned Super-Region Quad Classifiers & Prefix Alignment
// =============================================================================

// Spread `0xF` across every 4-bit nibble `[4q..4q+3]` whose 4 bits in
// `combPadded` are all 1 (`0x1111111111111111ULL * 0xFULL == ~0ULL` with zero
// cross-nibble carry).
static inline uint64_t HelixSwar_FullQuadsMask64(uint64_t combPadded) {
    uint64_t p2 = combPadded & (combPadded >> 1);
    uint64_t anchors = p2 & (p2 >> 2) & 0x1111111111111111ULL;
    return anchors * 0xFULL;
}

// Spread `0xF` across every 4-bit nibble `[4q..4q+3]` containing at least one
// set bit in `occBits`.
static inline uint64_t HelixSwar_TaintedQuadsMask64(uint64_t occBits) {
    uint64_t o2 = occBits | (occBits >> 1);
    uint64_t anchors = (o2 | (o2 >> 2)) & 0x1111111111111111ULL;
    return anchors * 0xFULL;
}

// Valid committed-region bitmask for 64-region bitmap word `wordIdx` without
// 64-bit shift UB.
static inline uint64_t HelixSwar_ValidWordMask64(uint32_t committed,
                                                 uint32_t wordIdx) {
    uint64_t base = (uint64_t)wordIdx << 6;
    if (base >= (uint64_t)committed) {
        return 0ULL;
    }
    uint32_t rem = committed - (uint32_t)base;
    return (rem >= 64U) ? ~0ULL : ((1ULL << rem) - 1ULL);
}

// Partition `tierBits & validMask` into three pairwise-disjoint 64-bit masks
// whose bitwise OR equals `tierBits & validMask`:
//   - `*outYoungPartial`: free bits in partial quads with zero non-Young occ
//   - `*outOldPartial`:   free bits in partial quads with >= 1 non-Young occ
//   - `*outPaddedFull`:   free bits in complete 4-aligned quads (padding bits
//                         `>= committed` with 1s so non-multiple-of-4 committed
//                         tails remain clean for `TryShrinkTail`)
static inline void HelixSwar_PartitionQuadClasses64(
    uint64_t tierBits, uint64_t freeComb, uint64_t youngBits,
    uint64_t validMask, uint64_t *outYoungPartial, uint64_t *outOldPartial,
    uint64_t *outPaddedFull) {
    uint64_t tValid = tierBits & validMask;
    uint64_t fValid = freeComb & validMask;
    uint64_t combPadded = fValid | ~validMask;
    uint64_t fullMask = HelixSwar_FullQuadsMask64(combPadded);
    uint64_t nonYoungOcc = (~fValid & ~youngBits) & validMask;
    uint64_t oldTaintMask = HelixSwar_TaintedQuadsMask64(nonYoungOcc);
    uint64_t partialBits = tValid & ~fullMask;
    *outYoungPartial = partialBits & ~oldTaintMask;
    *outOldPartial = partialBits & oldTaintMask;
    *outPaddedFull = tValid & fullMask;
}

// Extend a deferred-reclamation prefix `want` up to the end of any contiguous
// 4-aligned quad run `(ids[k] >> 2) == (ids[k - 1] >> 2)` so evacuated 4-region
// Medium Super-Regions are never split across reclamation batches.
static inline uint32_t HelixSwar_AlignReclaimPrefixToQuad(const uint32_t *ids,
                                                          uint32_t count,
                                                          uint32_t want) {
    if (want == 0U || want >= count) {
        return (want < count) ? want : count;
    }
    uint32_t k = want;
    while (k < count && (ids[k] >> 2) == (ids[k - 1U] >> 2)) {
        k++;
    }
    return k;
}

// =============================================================================
// Unseeded Bijective 64-Bit SWAR Hash Finalizer (`HelixSwar_Mix64`)
// =============================================================================
// Fast deterministic 2-multiply SplitMix64 bijective finalizer (`x == 0 <->
// Mix64(x) == 0`, full 64-bit avalanche into low-order mask bits) for trusted
// internal runtime open-addressed tables and deterministic PRNG streams. Never
// use on untrusted external string keys where HashDoS resistance is required.
static inline uint64_t HelixSwar_Mix64(uint64_t x) {
    x = (x ^ (x >> 30U)) * 0xBF58476D1CE4E5B9ULL;
    x = (x ^ (x >> 27U)) * 0x94D049BB133111EBULL;
    return x ^ (x >> 31U);
}

static inline uint64_t HelixSwar_MixPtr(const void *ptr) {
    return HelixSwar_Mix64((uint64_t)(uintptr_t)ptr >> 3U);
}

#endif // HELIX_SWAR_H

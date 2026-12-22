#ifndef HELIX_SIMD_H
#define HELIX_SIMD_H

#include <stdatomic.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include "HelixConstants.h"

// Cross-platform zero-dependency C11 SIMD helpers for Helix GC page-centric
// Old marking (8 KiB span bitmap diff/update and 4-wide reference slot
// filtering):
// - ARM64 (macOS / Linux / Windows): NEON (<arm_neon.h>)
// - x86_64 with -mavx2: AVX2 (<immintrin.h>)
// - x86_64 baseline: SSE2 (<emmintrin.h>)
// - RISC-V / PPC64 / LoongArch / 32-bit / TSan: portable C11 scalar fallback.

#if defined(__SANITIZE_THREAD__)
#define HELIX_SIMD_TSAN 1
#elif defined(__has_feature)
#if __has_feature(thread_sanitizer)
#define HELIX_SIMD_TSAN 1
#endif
#endif

#if !defined(HELIX_SIMD_TSAN) && (defined(__aarch64__) || defined(_M_ARM64))
#define HELIX_SIMD_NEON 1
#include <arm_neon.h>
#elif !defined(HELIX_SIMD_TSAN) && defined(__AVX2__)
#define HELIX_SIMD_AVX2 1
#include <immintrin.h>
#elif !defined(HELIX_SIMD_TSAN) &&                                             \
    (defined(__SSE2__) || defined(_M_X64) || defined(_M_AMD64))
#define HELIX_SIMD_SSE2 1
#include <emmintrin.h>
#endif

_Static_assert(
    HELIX_SPAN_WORDS == 16U,
    "HelixSimd span helpers expect 16 uint64_t words per 8 KiB span");

// Compute `outDiff[0..15] = seen[0..15] & ~scanned[0..15]`, update
// `scanned[0..15] |= outDiff[0..15]`, copy the updated scanned words into
// stack-local `outScanned[0..15]` (for race-free Dekker handoff after span
// release), and return true iff any new bit was found.
static inline bool HelixSimd_SpanDiffAndMark(const _Atomic(uint64_t) *seenWords,
                                             uint64_t *scannedWords,
                                             uint64_t outDiff[16],
                                             uint64_t outScanned[16]) {
#if defined(HELIX_SIMD_NEON)
    atomic_thread_fence(memory_order_acquire);
    const uint64_t *seen = (const uint64_t *)seenWords;
    uint64x2_t any = vdupq_n_u64(0);
    for (size_t i = 0; i < 16; i += 2) {
        uint64x2_t s = vld1q_u64(seen + i);
        uint64x2_t c = vld1q_u64(scannedWords + i);
        uint64x2_t d = vbicq_u64(s, c); // s & ~c
        uint64x2_t u = vorrq_u64(c, d); // c | s
        vst1q_u64(outDiff + i, d);
        vst1q_u64(scannedWords + i, u);
        vst1q_u64(outScanned + i, u);
        any = vorrq_u64(any, d);
    }
    return vmaxvq_u32(vreinterpretq_u32_u64(any)) != 0U;
#elif defined(HELIX_SIMD_AVX2)
    atomic_thread_fence(memory_order_acquire);
    const uint64_t *seen = (const uint64_t *)seenWords;
    __m256i any = _mm256_setzero_si256();
    for (size_t i = 0; i < 16; i += 4) {
        __m256i s = _mm256_loadu_si256((const __m256i *)(seen + i));
        __m256i c = _mm256_loadu_si256((const __m256i *)(scannedWords + i));
        __m256i d = _mm256_andnot_si256(c, s); // (~c) & s
        __m256i u = _mm256_or_si256(c, d);
        _mm256_storeu_si256((__m256i *)(outDiff + i), d);
        _mm256_storeu_si256((__m256i *)(scannedWords + i), u);
        _mm256_storeu_si256((__m256i *)(outScanned + i), u);
        any = _mm256_or_si256(any, d);
    }
    return _mm256_testz_si256(any, any) == 0;
#elif defined(HELIX_SIMD_SSE2)
    atomic_thread_fence(memory_order_acquire);
    const uint64_t *seen = (const uint64_t *)seenWords;
    __m128i any = _mm_setzero_si128();
    for (size_t i = 0; i < 16; i += 2) {
        __m128i s = _mm_loadu_si128((const __m128i *)(seen + i));
        __m128i c = _mm_loadu_si128((const __m128i *)(scannedWords + i));
        __m128i d = _mm_andnot_si128(c, s);
        __m128i u = _mm_or_si128(c, d);
        _mm_storeu_si128((__m128i *)(outDiff + i), d);
        _mm_storeu_si128((__m128i *)(scannedWords + i), u);
        _mm_storeu_si128((__m128i *)(outScanned + i), u);
        any = _mm_or_si128(any, d);
    }
    __m128i zero = _mm_setzero_si128();
    return _mm_movemask_epi8(_mm_cmpeq_epi8(any, zero)) != 0xFFFF;
#else
    uint64_t any = 0ULL;
    for (size_t i = 0; i < 16; i++) {
        uint64_t s = atomic_load_explicit(&seenWords[i], memory_order_acquire);
        uint64_t c = scannedWords[i];
        uint64_t d = s & ~c;
        uint64_t u = c | d;
        outDiff[i] = d;
        scannedWords[i] = u;
        outScanned[i] = u;
        any |= d;
    }
    return any != 0ULL;
#endif
}

// Dekker post-release check: returns true iff `seen[0..15] & ~localScanned`
// has any newly arrived bit. Reads only stack-local `localScanned` so another
// worker owning the span may concurrently write shared `scannedBitmap`.
static inline bool HelixSimd_SpanHasPending(const _Atomic(uint64_t) *seenWords,
                                            const uint64_t localScanned[16]) {
#if defined(HELIX_SIMD_NEON)
    const uint64_t *seen = (const uint64_t *)seenWords;
    uint64x2_t any = vdupq_n_u64(0);
    for (size_t i = 0; i < 16; i += 2) {
        uint64x2_t s = vld1q_u64(seen + i);
        uint64x2_t c = vld1q_u64(localScanned + i);
        any = vorrq_u64(any, vbicq_u64(s, c));
    }
    return vmaxvq_u32(vreinterpretq_u32_u64(any)) != 0U;
#elif defined(HELIX_SIMD_AVX2)
    const uint64_t *seen = (const uint64_t *)seenWords;
    __m256i any = _mm256_setzero_si256();
    for (size_t i = 0; i < 16; i += 4) {
        __m256i s = _mm256_loadu_si256((const __m256i *)(seen + i));
        __m256i c = _mm256_loadu_si256((const __m256i *)(localScanned + i));
        any = _mm256_or_si256(any, _mm256_andnot_si256(c, s));
    }
    return _mm256_testz_si256(any, any) == 0;
#elif defined(HELIX_SIMD_SSE2)
    const uint64_t *seen = (const uint64_t *)seenWords;
    __m128i any = _mm_setzero_si128();
    for (size_t i = 0; i < 16; i += 2) {
        __m128i s = _mm_loadu_si128((const __m128i *)(seen + i));
        __m128i c = _mm_loadu_si128((const __m128i *)(localScanned + i));
        any = _mm_or_si128(any, _mm_andnot_si128(c, s));
    }
    __m128i zero = _mm_setzero_si128();
    return _mm_movemask_epi8(_mm_cmpeq_epi8(any, zero)) != 0xFFFF;
#else
    uint64_t any = 0ULL;
    for (size_t i = 0; i < 16; i++) {
        uint64_t s = atomic_load_explicit(&seenWords[i], memory_order_relaxed);
        any |= (s & ~localScanned[i]);
    }
    return any != 0ULL;
#endif
}

// 4-wide reference slot filter: returns a 4-bit mask where bit `k` is 1 iff
// `vals[k] != 0 && (vals[k] - heapBase) < heapSize`. Assumes `heapBase > 0`.
static inline uint32_t HelixSimd_InHeapMask4(const uintptr_t vals[4],
                                             uintptr_t heapBase,
                                             size_t heapSize) {
#if defined(HELIX_SIMD_NEON) && (UINTPTR_MAX == UINT64_MAX)
    uint64x2_t v01 = vld1q_u64((const uint64_t *)&vals[0]);
    uint64x2_t v23 = vld1q_u64((const uint64_t *)&vals[2]);
    uint64x2_t any = vorrq_u64(v01, v23);
    if (vmaxvq_u32(vreinterpretq_u32_u64(any)) == 0U)
        return 0U;
    uint64x2_t baseV = vdupq_n_u64((uint64_t)heapBase);
    uint64x2_t sizeV = vdupq_n_u64((uint64_t)heapSize);
    uint64x2_t m01 = vcltq_u64(vsubq_u64(v01, baseV), sizeV);
    uint64x2_t m23 = vcltq_u64(vsubq_u64(v23, baseV), sizeV);
    return (uint32_t)((vgetq_lane_u64(m01, 0) & 1U) |
                      ((vgetq_lane_u64(m01, 1) & 1U) << 1) |
                      ((vgetq_lane_u64(m23, 0) & 1U) << 2) |
                      ((vgetq_lane_u64(m23, 1) & 1U) << 3));
#elif defined(HELIX_SIMD_AVX2) && (UINTPTR_MAX == UINT64_MAX)
    __m256i v = _mm256_loadu_si256((const __m256i *)vals);
    if (_mm256_testz_si256(v, v) != 0)
        return 0U;
    const uint64_t signBit = 0x8000000000000000ULL;
    __m256i baseV = _mm256_set1_epi64x((long long)heapBase);
    __m256i signV = _mm256_set1_epi64x((long long)signBit);
    __m256i limV = _mm256_set1_epi64x((long long)(heapSize ^ signBit));
    __m256i diff = _mm256_xor_si256(_mm256_sub_epi64(v, baseV), signV);
    __m256i cmp = _mm256_cmpgt_epi64(limV, diff);
    return (uint32_t)_mm256_movemask_pd(_mm256_castsi256_pd(cmp));
#else
    if ((vals[0] | vals[1] | vals[2] | vals[3]) == 0)
        return 0U;
    uint32_t mask = 0U;
    if ((vals[0] - heapBase) < heapSize)
        mask |= 1U;
    if ((vals[1] - heapBase) < heapSize)
        mask |= 2U;
    if ((vals[2] - heapBase) < heapSize)
        mask |= 4U;
    if ((vals[3] - heapBase) < heapSize)
        mask |= 8U;
    return mask;
#endif
}

// SWAR: return the byte index [0..7] of the first non-zero byte in a non-zero
// 64-bit word loaded from memory (O(1) via ctzll/clzll, zero byte-loop).
static inline size_t helixSwarFirstNonZeroByte(uint64_t w) {
#if defined(__BYTE_ORDER__) && (__BYTE_ORDER__ == __ORDER_BIG_ENDIAN__)
    return (size_t)(__builtin_clzll(w) >> 3);
#else
    return (size_t)(__builtin_ctzll(w) >> 3);
#endif
}

// Return the smallest index `i` in `[start, end)` where `cards[i] != 0`, or
// `end` if the entire range is clean. Uses 64-byte (full cache-line) SIMD
// clean-card skipping plus O(1) SWAR ctz byte extraction.
static inline size_t HelixSimd_FindNextDirtyCard(const uint8_t *cards,
                                                 size_t start, size_t end) {
    size_t c = start;
#if defined(HELIX_SIMD_NEON)
    while (c + 64U <= end) {
        uint8x16_t v0 = vld1q_u8(cards + c);
        uint8x16_t v1 = vld1q_u8(cards + c + 16U);
        uint8x16_t v2 = vld1q_u8(cards + c + 32U);
        uint8x16_t v3 = vld1q_u8(cards + c + 48U);
        uint8x16_t any = vorrq_u8(vorrq_u8(v0, v1), vorrq_u8(v2, v3));
        if (vmaxvq_u8(any) != 0U) {
            break;
        }
        c += 64U;
    }
    while (c + 16U <= end) {
        uint8x16_t v = vld1q_u8(cards + c);
        if (vmaxvq_u8(v) != 0U) {
            break;
        }
        c += 16U;
    }
#elif defined(HELIX_SIMD_AVX2)
    while (c + 64U <= end) {
        __m256i v0 = _mm256_loadu_si256((const __m256i *)(cards + c));
        __m256i v1 = _mm256_loadu_si256((const __m256i *)(cards + c + 32U));
        __m256i any = _mm256_or_si256(v0, v1);
        if (_mm256_testz_si256(any, any) == 0) {
            break;
        }
        c += 64U;
    }
    const __m256i zero256 = _mm256_setzero_si256();
    while (c + 32U <= end) {
        __m256i v = _mm256_loadu_si256((const __m256i *)(cards + c));
        uint32_t eqMask =
            (uint32_t)_mm256_movemask_epi8(_mm256_cmpeq_epi8(v, zero256));
        uint32_t nzMask = ~eqMask;
        if (nzMask != 0U) {
            return c + (size_t)__builtin_ctz(nzMask);
        }
        c += 32U;
    }
#elif defined(HELIX_SIMD_SSE2)
    const __m128i zero128 = _mm_setzero_si128();
    while (c + 64U <= end) {
        __m128i v0 = _mm_loadu_si128((const __m128i *)(cards + c));
        __m128i v1 = _mm_loadu_si128((const __m128i *)(cards + c + 16U));
        __m128i v2 = _mm_loadu_si128((const __m128i *)(cards + c + 32U));
        __m128i v3 = _mm_loadu_si128((const __m128i *)(cards + c + 48U));
        __m128i any = _mm_or_si128(_mm_or_si128(v0, v1), _mm_or_si128(v2, v3));
        if (_mm_movemask_epi8(_mm_cmpeq_epi8(any, zero128)) != 0xFFFF) {
            break;
        }
        c += 64U;
    }
    while (c + 16U <= end) {
        __m128i v = _mm_loadu_si128((const __m128i *)(cards + c));
        uint32_t eqMask =
            (uint32_t)_mm_movemask_epi8(_mm_cmpeq_epi8(v, zero128));
        uint32_t nzMask = (~eqMask) & 0xFFFFU;
        if (nzMask != 0U) {
            return c + (size_t)__builtin_ctz(nzMask);
        }
        c += 16U;
    }
#endif
    while (c + 8U <= end) {
        uint64_t w;
        __builtin_memcpy(&w, cards + c, sizeof(uint64_t));
        if (w != 0ULL) {
            return c + helixSwarFirstNonZeroByte(w);
        }
        c += 8U;
    }
    while (c < end && cards[c] == 0U) {
        c++;
    }
    return c;
}

// Return the smallest index `i` in `[start, end)` where `(a[i] | b[i]) != 0`,
// or `end` if both tables are clean throughout `[start, end)`.
static inline size_t HelixSimd_FindNextDirtyCardPair(const uint8_t *a,
                                                     const uint8_t *b,
                                                     size_t start, size_t end) {
    size_t c = start;
#if defined(HELIX_SIMD_NEON)
    while (c + 64U <= end) {
        uint8x16_t u0 = vorrq_u8(vld1q_u8(a + c), vld1q_u8(b + c));
        uint8x16_t u1 = vorrq_u8(vld1q_u8(a + c + 16U), vld1q_u8(b + c + 16U));
        uint8x16_t u2 = vorrq_u8(vld1q_u8(a + c + 32U), vld1q_u8(b + c + 32U));
        uint8x16_t u3 = vorrq_u8(vld1q_u8(a + c + 48U), vld1q_u8(b + c + 48U));
        uint8x16_t any = vorrq_u8(vorrq_u8(u0, u1), vorrq_u8(u2, u3));
        if (vmaxvq_u8(any) != 0U) {
            break;
        }
        c += 64U;
    }
    while (c + 16U <= end) {
        uint8x16_t u = vorrq_u8(vld1q_u8(a + c), vld1q_u8(b + c));
        if (vmaxvq_u8(u) != 0U) {
            break;
        }
        c += 16U;
    }
#elif defined(HELIX_SIMD_AVX2)
    while (c + 64U <= end) {
        __m256i u0 =
            _mm256_or_si256(_mm256_loadu_si256((const __m256i *)(a + c)),
                            _mm256_loadu_si256((const __m256i *)(b + c)));
        __m256i u1 =
            _mm256_or_si256(_mm256_loadu_si256((const __m256i *)(a + c + 32U)),
                            _mm256_loadu_si256((const __m256i *)(b + c + 32U)));
        __m256i any = _mm256_or_si256(u0, u1);
        if (_mm256_testz_si256(any, any) == 0) {
            break;
        }
        c += 64U;
    }
    const __m256i zero256 = _mm256_setzero_si256();
    while (c + 32U <= end) {
        __m256i u =
            _mm256_or_si256(_mm256_loadu_si256((const __m256i *)(a + c)),
                            _mm256_loadu_si256((const __m256i *)(b + c)));
        uint32_t eqMask =
            (uint32_t)_mm256_movemask_epi8(_mm256_cmpeq_epi8(u, zero256));
        uint32_t nzMask = ~eqMask;
        if (nzMask != 0U) {
            return c + (size_t)__builtin_ctz(nzMask);
        }
        c += 32U;
    }
#elif defined(HELIX_SIMD_SSE2)
    const __m128i zero128 = _mm_setzero_si128();
    while (c + 64U <= end) {
        __m128i u0 = _mm_or_si128(_mm_loadu_si128((const __m128i *)(a + c)),
                                  _mm_loadu_si128((const __m128i *)(b + c)));
        __m128i u1 =
            _mm_or_si128(_mm_loadu_si128((const __m128i *)(a + c + 16U)),
                         _mm_loadu_si128((const __m128i *)(b + c + 16U)));
        __m128i u2 =
            _mm_or_si128(_mm_loadu_si128((const __m128i *)(a + c + 32U)),
                         _mm_loadu_si128((const __m128i *)(b + c + 32U)));
        __m128i u3 =
            _mm_or_si128(_mm_loadu_si128((const __m128i *)(a + c + 48U)),
                         _mm_loadu_si128((const __m128i *)(b + c + 48U)));
        __m128i any = _mm_or_si128(_mm_or_si128(u0, u1), _mm_or_si128(u2, u3));
        if (_mm_movemask_epi8(_mm_cmpeq_epi8(any, zero128)) != 0xFFFF) {
            break;
        }
        c += 64U;
    }
    while (c + 16U <= end) {
        __m128i u = _mm_or_si128(_mm_loadu_si128((const __m128i *)(a + c)),
                                 _mm_loadu_si128((const __m128i *)(b + c)));
        uint32_t eqMask =
            (uint32_t)_mm_movemask_epi8(_mm_cmpeq_epi8(u, zero128));
        uint32_t nzMask = (~eqMask) & 0xFFFFU;
        if (nzMask != 0U) {
            return c + (size_t)__builtin_ctz(nzMask);
        }
        c += 16U;
    }
#endif
    while (c + 8U <= end) {
        uint64_t wa, wb;
        __builtin_memcpy(&wa, a + c, sizeof(uint64_t));
        __builtin_memcpy(&wb, b + c, sizeof(uint64_t));
        uint64_t w = wa | wb;
        if (w != 0ULL) {
            return c + helixSwarFirstNonZeroByte(w);
        }
        c += 8U;
    }
    while (c < end && (a[c] | b[c]) == 0U) {
        c++;
    }
    return c;
}

// Return the smallest index `i` in `[start, end)` where
// `(a[i] | b[i] | d[i]) != 0`, or `end` if all three tables are clean
// throughout `[start, end)`. Used by `helix_workerOldMergeCards` to merge
// `oldGroupDrainCards`, `oldGroupCardSnapshot`, and clear `oldGroupDeltaSnap`
// in a single SIMD pass.
static inline size_t
HelixSimd_FindNextDirtyCardTriple(const uint8_t *a, const uint8_t *b,
                                  const uint8_t *d, size_t start, size_t end) {
    size_t c = start;
#if defined(HELIX_SIMD_NEON)
    while (c + 64U <= end) {
        uint8x16_t u0 = vorrq_u8(vorrq_u8(vld1q_u8(a + c), vld1q_u8(b + c)),
                                 vld1q_u8(d + c));
        uint8x16_t u1 =
            vorrq_u8(vorrq_u8(vld1q_u8(a + c + 16U), vld1q_u8(b + c + 16U)),
                     vld1q_u8(d + c + 16U));
        uint8x16_t u2 =
            vorrq_u8(vorrq_u8(vld1q_u8(a + c + 32U), vld1q_u8(b + c + 32U)),
                     vld1q_u8(d + c + 32U));
        uint8x16_t u3 =
            vorrq_u8(vorrq_u8(vld1q_u8(a + c + 48U), vld1q_u8(b + c + 48U)),
                     vld1q_u8(d + c + 48U));
        uint8x16_t any = vorrq_u8(vorrq_u8(u0, u1), vorrq_u8(u2, u3));
        if (vmaxvq_u8(any) != 0U) {
            break;
        }
        c += 64U;
    }
    while (c + 16U <= end) {
        uint8x16_t u = vorrq_u8(vorrq_u8(vld1q_u8(a + c), vld1q_u8(b + c)),
                                vld1q_u8(d + c));
        if (vmaxvq_u8(u) != 0U) {
            break;
        }
        c += 16U;
    }
#elif defined(HELIX_SIMD_AVX2)
    while (c + 64U <= end) {
        __m256i u0 = _mm256_or_si256(
            _mm256_or_si256(_mm256_loadu_si256((const __m256i *)(a + c)),
                            _mm256_loadu_si256((const __m256i *)(b + c))),
            _mm256_loadu_si256((const __m256i *)(d + c)));
        __m256i u1 = _mm256_or_si256(
            _mm256_or_si256(_mm256_loadu_si256((const __m256i *)(a + c + 32U)),
                            _mm256_loadu_si256((const __m256i *)(b + c + 32U))),
            _mm256_loadu_si256((const __m256i *)(d + c + 32U)));
        __m256i any = _mm256_or_si256(u0, u1);
        if (_mm256_testz_si256(any, any) == 0) {
            break;
        }
        c += 64U;
    }
    const __m256i zero256 = _mm256_setzero_si256();
    while (c + 32U <= end) {
        __m256i u = _mm256_or_si256(
            _mm256_or_si256(_mm256_loadu_si256((const __m256i *)(a + c)),
                            _mm256_loadu_si256((const __m256i *)(b + c))),
            _mm256_loadu_si256((const __m256i *)(d + c)));
        uint32_t eqMask =
            (uint32_t)_mm256_movemask_epi8(_mm256_cmpeq_epi8(u, zero256));
        uint32_t nzMask = ~eqMask;
        if (nzMask != 0U) {
            return c + (size_t)__builtin_ctz(nzMask);
        }
        c += 32U;
    }
#elif defined(HELIX_SIMD_SSE2)
    const __m128i zero128 = _mm_setzero_si128();
    while (c + 64U <= end) {
        __m128i u0 = _mm_or_si128(
            _mm_or_si128(_mm_loadu_si128((const __m128i *)(a + c)),
                         _mm_loadu_si128((const __m128i *)(b + c))),
            _mm_loadu_si128((const __m128i *)(d + c)));
        __m128i u1 = _mm_or_si128(
            _mm_or_si128(_mm_loadu_si128((const __m128i *)(a + c + 16U)),
                         _mm_loadu_si128((const __m128i *)(b + c + 16U))),
            _mm_loadu_si128((const __m128i *)(d + c + 16U)));
        __m128i u2 = _mm_or_si128(
            _mm_or_si128(_mm_loadu_si128((const __m128i *)(a + c + 32U)),
                         _mm_loadu_si128((const __m128i *)(b + c + 32U))),
            _mm_loadu_si128((const __m128i *)(d + c + 32U)));
        __m128i u3 = _mm_or_si128(
            _mm_or_si128(_mm_loadu_si128((const __m128i *)(a + c + 48U)),
                         _mm_loadu_si128((const __m128i *)(b + c + 48U))),
            _mm_loadu_si128((const __m128i *)(d + c + 48U)));
        __m128i any = _mm_or_si128(_mm_or_si128(u0, u1), _mm_or_si128(u2, u3));
        if (_mm_movemask_epi8(_mm_cmpeq_epi8(any, zero128)) != 0xFFFF) {
            break;
        }
        c += 64U;
    }
    while (c + 16U <= end) {
        __m128i u = _mm_or_si128(
            _mm_or_si128(_mm_loadu_si128((const __m128i *)(a + c)),
                         _mm_loadu_si128((const __m128i *)(b + c))),
            _mm_loadu_si128((const __m128i *)(d + c)));
        uint32_t eqMask =
            (uint32_t)_mm_movemask_epi8(_mm_cmpeq_epi8(u, zero128));
        uint32_t nzMask = (~eqMask) & 0xFFFFU;
        if (nzMask != 0U) {
            return c + (size_t)__builtin_ctz(nzMask);
        }
        c += 16U;
    }
#endif
    while (c + 8U <= end) {
        uint64_t wa, wb, wd;
        __builtin_memcpy(&wa, a + c, sizeof(uint64_t));
        __builtin_memcpy(&wb, b + c, sizeof(uint64_t));
        __builtin_memcpy(&wd, d + c, sizeof(uint64_t));
        uint64_t w = wa | wb | wd;
        if (w != 0ULL) {
            return c + helixSwarFirstNonZeroByte(w);
        }
        c += 8U;
    }
    while (c < end && (a[c] | b[c] | d[c]) == 0U) {
        c++;
    }
    return c;
}

#endif // HELIX_SIMD_H

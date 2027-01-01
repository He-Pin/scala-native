#ifndef HELIX_SIMD_H
#define HELIX_SIMD_H

#include <stdatomic.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include "HelixConstants.h"
#include "HelixSwar.h"

// Cross-platform zero-dependency C11 SIMD helpers for Helix GC page-centric
// Old marking (8 KiB span bitmap diff/update), 4/8-wide conservative stack &
// reference slot filtering, and 64B dirty-card sweeps:
// - ARM64 (macOS / Linux / Windows) & ARMv7 NEON (Linux / Android / watchOS):
//   NEON (<arm_neon.h>)
// - x86_64 with -mavx2: AVX2 (<immintrin.h>)
// - x86_64 with -msse4.2: SSE4.2 (<nmmintrin.h>)
// - x86_64 baseline: SSE2 (<emmintrin.h>)
// - RISC-V / PPC64 / LoongArch / non-NEON 32-bit / TSan: portable C11 SWAR.

#if defined(__SANITIZE_THREAD__)
#define HELIX_SIMD_TSAN 1
#elif defined(__has_feature)
#if __has_feature(thread_sanitizer)
#define HELIX_SIMD_TSAN 1
#endif
#endif

#if defined(HELIX_SIMD_TSAN) || defined(__CPROVER__) ||                        \
    defined(__SANITIZE_MEMORY__) || defined(__SANITIZE_UNDEFINED__)
#define HELIX_SIMD_ATOMIC_FALLBACK 1
#elif defined(__has_feature)
#if __has_feature(memory_sanitizer) ||                                         \
    __has_feature(undefined_behavior_sanitizer)
#define HELIX_SIMD_ATOMIC_FALLBACK 1
#endif
#endif

#if defined(__SANITIZE_ADDRESS__) || defined(HELIX_SIMD_ATOMIC_FALLBACK)
#define HELIX_SIMD_NO_STREAM_STORE 1
#elif defined(__has_feature)
#if __has_feature(address_sanitizer)
#define HELIX_SIMD_NO_STREAM_STORE 1
#endif
#endif

#if defined(__clang__) && defined(__has_builtin)
#if __has_builtin(__builtin_nontemporal_store)
#define HELIX_SIMD_HAS_NT_STORE 1
#endif
#endif

#if defined(_MSC_VER)
#include <string.h>
#define HELIX_SIMD_MEMCPY(dst, src, n) memcpy((dst), (src), (n))
#define HELIX_SIMD_MEMSET(dst, val, n) memset((dst), (val), (n))
#else
#define HELIX_SIMD_MEMCPY(dst, src, n) __builtin_memcpy((dst), (src), (n))
#define HELIX_SIMD_MEMSET(dst, val, n) __builtin_memset((dst), (val), (n))
#endif

#if !defined(HELIX_SIMD_TSAN) && !defined(__CPROVER__) &&                      \
    !defined(HELIX_SIMD_FORCE_SWAR) &&                                         \
    ((defined(__aarch64__) && defined(__ARM_NEON)) || defined(_M_ARM64) ||     \
     ((defined(__arm__) || defined(_M_ARM)) &&                                 \
      (defined(__ARM_NEON) || defined(__ARM_NEON__))))
#define HELIX_SIMD_NEON 1
#if defined(__aarch64__) || defined(_M_ARM64)
#define HELIX_SIMD_NEON_AARCH64 1
#endif
#include <arm_neon.h>
#elif !defined(HELIX_SIMD_TSAN) && !defined(__CPROVER__) &&                    \
    !defined(HELIX_SIMD_FORCE_SWAR) && defined(__AVX2__)
#define HELIX_SIMD_AVX2 1
#include <immintrin.h>
#elif !defined(HELIX_SIMD_TSAN) && !defined(__CPROVER__) &&                    \
    !defined(HELIX_SIMD_FORCE_SWAR) &&                                         \
    (defined(__SSE2__) || defined(_M_X64) || defined(_M_AMD64))
#define HELIX_SIMD_SSE2 1
#if defined(__SSE4_2__)
#include <nmmintrin.h>
#else
#include <emmintrin.h>
#endif
#endif

// Sever C11 `_Atomic(T)` pointer provenance and surround concurrent SIMD
// heuristic pre-filter reads with single-thread acquire/acq_rel compiler fences
// so ThinLTO / FullLTO GVN & LICM cannot CSE, hoist, or alias non-atomic vector
// loads against concurrent `_Atomic` RMWs (0 extra machine instructions). Under
// TSan / MSan / UBSan / CBMC (`HELIX_SIMD_ATOMIC_FALLBACK`), concurrent
// `_Atomic` readers fall back cleanly to standard `atomic_load_explicit` loops.
static inline const void *helixSimdLaunderAtomicRead(const void *ptr) {
    atomic_signal_fence(memory_order_acquire);
#if defined(__GNUC__) || defined(__clang__)
    __asm__("" : "+r"(ptr));
#endif
    return ptr;
}

#if defined(HELIX_SIMD_NEON)
// Portability shims bridging AArch64-only horizontal/unzip NEON intrinsics to
// standard ARMv7 Advanced SIMD (`-mfpu=neon` / `armv7k`). On AArch64 every
// helper compiles directly to the single native AArch64 instruction.
static inline bool helixNeonAnyNonZeroU32(uint32x4_t v) {
#if defined(HELIX_SIMD_NEON_AARCH64)
    return vmaxvq_u32(v) != 0U;
#else
    uint64x2_t u = vreinterpretq_u64_u32(v);
    return vget_lane_u64(vorr_u64(vget_low_u64(u), vget_high_u64(u)), 0) !=
           0ULL;
#endif
}

static inline uint32_t helixNeonAddlvU8(uint8x16_t v) {
#if defined(HELIX_SIMD_NEON_AARCH64)
    return (uint32_t)vaddlvq_u8(v);
#else
    uint64x2_t s = vpaddlq_u32(vpaddlq_u16(vpaddlq_u8(v)));
    return (uint32_t)(vgetq_lane_u64(s, 0) + vgetq_lane_u64(s, 1));
#endif
}

static inline uint32_t helixNeonAddvU16(uint16x8_t v) {
#if defined(HELIX_SIMD_NEON_AARCH64)
    return (uint32_t)vaddvq_u16(v);
#else
    uint64x2_t s = vpaddlq_u32(vpaddlq_u16(v));
    return (uint32_t)(vgetq_lane_u64(s, 0) + vgetq_lane_u64(s, 1));
#endif
}

static inline uint32_t helixNeonAddvU32(uint32x4_t v) {
#if defined(HELIX_SIMD_NEON_AARCH64)
    return vaddvq_u32(v);
#else
    uint32x2_t s = vadd_u32(vget_low_u32(v), vget_high_u32(v));
    s = vpadd_u32(s, s);
    return vget_lane_u32(s, 0);
#endif
}

static inline uint8x16_t helixNeonPaddU8(uint8x16_t a, uint8x16_t b) {
#if defined(HELIX_SIMD_NEON_AARCH64)
    return vpaddq_u8(a, b);
#else
    return vcombine_u8(vpadd_u8(vget_low_u8(a), vget_high_u8(a)),
                       vpadd_u8(vget_low_u8(b), vget_high_u8(b)));
#endif
}

static inline uint16x8_t helixNeonUzp1U16(uint16x8_t a, uint16x8_t b) {
#if defined(HELIX_SIMD_NEON_AARCH64)
    return vuzp1q_u16(a, b);
#else
    return vuzpq_u16(a, b).val[0];
#endif
}

static inline uint8x16_t helixNeonUzp1U8(uint8x16_t a, uint8x16_t b) {
#if defined(HELIX_SIMD_NEON_AARCH64)
    return vuzp1q_u8(a, b);
#else
    return vuzpq_u8(a, b).val[0];
#endif
}

static inline uint32x4_t helixNeonNonZeroMaskU64Pair(uint64x2_t a,
                                                     uint64x2_t b) {
#if defined(HELIX_SIMD_NEON_AARCH64)
    uint64x2_t ta = vtstq_u64(a, a);
    uint64x2_t tb = vtstq_u64(b, b);
    return vuzp1q_u32(vreinterpretq_u32_u64(ta), vreinterpretq_u32_u64(tb));
#else
    uint32x4x2_t u =
        vuzpq_u32(vreinterpretq_u32_u64(a), vreinterpretq_u32_u64(b));
    uint32x4_t nz = vorrq_u32(u.val[0], u.val[1]);
    return vtstq_u32(nz, nz);
#endif
}
#endif

#if defined(HELIX_SIMD_AVX2)
static inline __m256i helixSimdLoadu256(const void *ptr) {
    __m256i v;
    HELIX_SIMD_MEMCPY(&v, ptr, sizeof(v));
    return v;
}
static inline void helixSimdStoreu256(void *ptr, __m256i v) {
    HELIX_SIMD_MEMCPY(ptr, &v, sizeof(v));
}
#endif

#if defined(HELIX_SIMD_SSE2) || defined(HELIX_SIMD_AVX2)
static inline __m128i helixSimdLoadu128(const void *ptr) {
    __m128i v;
    HELIX_SIMD_MEMCPY(&v, ptr, sizeof(v));
    return v;
}
static inline void helixSimdStoreu128(void *ptr, __m128i v) {
    HELIX_SIMD_MEMCPY(ptr, &v, sizeof(v));
}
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
#if !defined(HELIX_SIMD_ATOMIC_FALLBACK) && defined(HELIX_SIMD_NEON)
    atomic_thread_fence(memory_order_acquire);
    const uint64_t *seen =
        (const uint64_t *)helixSimdLaunderAtomicRead((const void *)seenWords);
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
    return helixNeonAnyNonZeroU32(vreinterpretq_u32_u64(any));
#elif !defined(HELIX_SIMD_ATOMIC_FALLBACK) && defined(HELIX_SIMD_AVX2)
    atomic_thread_fence(memory_order_acquire);
    const uint64_t *seen =
        (const uint64_t *)helixSimdLaunderAtomicRead((const void *)seenWords);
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
#elif !defined(HELIX_SIMD_ATOMIC_FALLBACK) && defined(HELIX_SIMD_SSE2)
    atomic_thread_fence(memory_order_acquire);
    const uint64_t *seen =
        (const uint64_t *)helixSimdLaunderAtomicRead((const void *)seenWords);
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
#if !defined(HELIX_SIMD_ATOMIC_FALLBACK) && defined(HELIX_SIMD_NEON)
    const uint64_t *seen =
        (const uint64_t *)helixSimdLaunderAtomicRead((const void *)seenWords);
    uint64x2_t any = vdupq_n_u64(0);
    for (size_t i = 0; i < 16; i += 2) {
        uint64x2_t s = vld1q_u64(seen + i);
        uint64x2_t c = vld1q_u64(localScanned + i);
        any = vorrq_u64(any, vbicq_u64(s, c));
    }
    return helixNeonAnyNonZeroU32(vreinterpretq_u32_u64(any));
#elif !defined(HELIX_SIMD_ATOMIC_FALLBACK) && defined(HELIX_SIMD_AVX2)
    const uint64_t *seen =
        (const uint64_t *)helixSimdLaunderAtomicRead((const void *)seenWords);
    __m256i any = _mm256_setzero_si256();
    for (size_t i = 0; i < 16; i += 4) {
        __m256i s = helixSimdLoadu256(seen + i);
        __m256i c = _mm256_loadu_si256((const __m256i *)(localScanned + i));
        any = _mm256_or_si256(any, _mm256_andnot_si256(c, s));
    }
    return _mm256_testz_si256(any, any) == 0;
#elif !defined(HELIX_SIMD_ATOMIC_FALLBACK) && defined(HELIX_SIMD_SSE2)
    const uint64_t *seen =
        (const uint64_t *)helixSimdLaunderAtomicRead((const void *)seenWords);
    __m128i any = _mm_setzero_si128();
    for (size_t i = 0; i < 16; i += 2) {
        __m128i s = helixSimdLoadu128(seen + i);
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

// 12.5% Green Tea span density gate (Go BSD-3-Clause `mgcmark_greenteagc.go`
// insight): an 8 KiB span holds 1024 granules (~256 typical 32B objects);
// >= 32 newly marked objects (12.5% density) switches `sweepOldSpan` from
// sparse per-object `ctzll` lookahead prefetching into sequential dense word-
// prefetched buffered scanning.
#define HELIX_SPAN_DENSE_THRESHOLD 32U

static inline uint32_t HelixSimd_SpanPopcount16(const uint64_t diff[16]) {
#if defined(HELIX_SIMD_NEON)
    const uint8_t *bytes = (const uint8_t *)diff;
    uint8x16_t acc0 = vcntq_u8(vld1q_u8(bytes + 0U));
    uint8x16_t acc1 = vcntq_u8(vld1q_u8(bytes + 16U));
    acc0 = vaddq_u8(acc0, vcntq_u8(vld1q_u8(bytes + 32U)));
    acc1 = vaddq_u8(acc1, vcntq_u8(vld1q_u8(bytes + 48U)));
    acc0 = vaddq_u8(acc0, vcntq_u8(vld1q_u8(bytes + 64U)));
    acc1 = vaddq_u8(acc1, vcntq_u8(vld1q_u8(bytes + 80U)));
    acc0 = vaddq_u8(acc0, vcntq_u8(vld1q_u8(bytes + 96U)));
    acc1 = vaddq_u8(acc1, vcntq_u8(vld1q_u8(bytes + 112U)));
    // Each lane of acc0/acc1 is <= 32, so acc0 + acc1 <= 64 (no uint8
    // overflow); horizontal widen-sum returns exact bit count (<= 1024).
    return helixNeonAddlvU8(vaddq_u8(acc0, acc1));
#elif defined(HELIX_SIMD_AVX2)
    // 4x 256-bit nibble-LUT `vpshufb` + `vpsadbw` (each uint8 lane <= 4 * 8 =
    // 32 -> zero uint8 overflow).
    const __m256i lut =
        _mm256_setr_epi8(0, 1, 1, 2, 1, 2, 2, 3, 1, 2, 2, 3, 2, 3, 3, 4, 0, 1,
                         1, 2, 1, 2, 2, 3, 1, 2, 2, 3, 2, 3, 3, 4);
    const __m256i lowMask = _mm256_set1_epi8(0x0F);
    const __m256i zero = _mm256_setzero_si256();
    __m256i acc = zero;
    for (size_t i = 0U; i < 4U; i++) {
        __m256i v = _mm256_loadu_si256((const __m256i *)&diff[i * 4U]);
        __m256i lo = _mm256_shuffle_epi8(lut, _mm256_and_si256(v, lowMask));
        __m256i hi = _mm256_shuffle_epi8(
            lut, _mm256_and_si256(_mm256_srli_epi16(v, 4), lowMask));
        acc = _mm256_add_epi8(acc, _mm256_add_epi8(lo, hi));
    }
    __m256i sad = _mm256_sad_epu8(acc, zero);
    __m128i lo128 = _mm256_castsi256_si128(sad);
    __m128i hi128 = _mm256_extracti128_si256(sad, 1);
    __m128i sum128 = _mm_add_epi64(lo128, hi128);
    uint64_t total = (uint64_t)_mm_cvtsi128_si64(sum128) +
                     (uint64_t)_mm_cvtsi128_si64(_mm_srli_si128(sum128, 8));
    return (uint32_t)total;
#elif !defined(HELIX_SIMD_TSAN) && defined(__POPCNT__)
    uint32_t total = 0U;
    for (size_t i = 0U; i < 16U; i++) {
        total += (uint32_t)__builtin_popcountll(diff[i]);
    }
    return total;
#else
    uint32_t total = 0U;
#if defined(__clang__)
    // Prevent Clang SSSE3 half-unrolled pshufb codegen bloat (~101 insns on
    // x86-64-v2 / x86_64 macOS without POPCNT/AVX2).
#pragma clang loop vectorize(disable) unroll(disable)
#endif
    for (size_t i = 0U; i < 16U; i++) {
        total += (uint32_t)HelixSwar_Popcount64(diff[i]);
    }
    return total;
#endif
}

static inline bool HelixSimd_IsSpanDense16(const uint64_t diff[16]) {
    return HelixSimd_SpanPopcount16(diff) >= HELIX_SPAN_DENSE_THRESHOLD;
}

// Single-pass fused `SpanDiffAndMark` + `SpanPopcount16`: computes
// `outDiff = seen & ~scanned`, updates `scannedWords` and `outScanned`, and
// accumulates exact newly marked granule count in-register (eliminating a
// second 128-byte load pass over `outDiff` in `sweepOldSpan`).
static inline uint32_t
HelixSimd_SpanDiffMarkAndCount(const _Atomic(uint64_t) *seenWords,
                               uint64_t *scannedWords, uint64_t outDiff[16],
                               uint64_t outScanned[16]) {
#if !defined(HELIX_SIMD_ATOMIC_FALLBACK) && defined(HELIX_SIMD_NEON)
    atomic_thread_fence(memory_order_acquire);
    const uint64_t *seen =
        (const uint64_t *)helixSimdLaunderAtomicRead((const void *)seenWords);
    uint8x16_t popAcc = vdupq_n_u8(0);
    for (size_t i = 0; i < 16; i += 2) {
        uint64x2_t s = vld1q_u64(seen + i);
        uint64x2_t c = vld1q_u64(scannedWords + i);
        uint64x2_t d = vbicq_u64(s, c);
        uint64x2_t u = vorrq_u64(c, d);
        vst1q_u64(outDiff + i, d);
        vst1q_u64(scannedWords + i, u);
        vst1q_u64(outScanned + i, u);
        popAcc = vaddq_u8(popAcc, vcntq_u8(vreinterpretq_u8_u64(d)));
    }
    return helixNeonAddlvU8(popAcc);
#elif !defined(HELIX_SIMD_ATOMIC_FALLBACK) && defined(HELIX_SIMD_AVX2)
    atomic_thread_fence(memory_order_acquire);
    const uint64_t *seen =
        (const uint64_t *)helixSimdLaunderAtomicRead((const void *)seenWords);
    const __m256i lut =
        _mm256_setr_epi8(0, 1, 1, 2, 1, 2, 2, 3, 1, 2, 2, 3, 2, 3, 3, 4, 0, 1,
                         1, 2, 1, 2, 2, 3, 1, 2, 2, 3, 2, 3, 3, 4);
    const __m256i lowMask = _mm256_set1_epi8(0x0F);
    const __m256i zero = _mm256_setzero_si256();
    __m256i acc = zero;
    for (size_t i = 0; i < 16; i += 4) {
        __m256i s = _mm256_loadu_si256((const __m256i *)(seen + i));
        __m256i c = _mm256_loadu_si256((const __m256i *)(scannedWords + i));
        __m256i d = _mm256_andnot_si256(c, s);
        __m256i u = _mm256_or_si256(c, d);
        _mm256_storeu_si256((__m256i *)(outDiff + i), d);
        _mm256_storeu_si256((__m256i *)(scannedWords + i), u);
        _mm256_storeu_si256((__m256i *)(outScanned + i), u);
        __m256i lo = _mm256_shuffle_epi8(lut, _mm256_and_si256(d, lowMask));
        __m256i hi = _mm256_shuffle_epi8(
            lut, _mm256_and_si256(_mm256_srli_epi16(d, 4), lowMask));
        acc = _mm256_add_epi8(acc, _mm256_add_epi8(lo, hi));
    }
    __m256i sad = _mm256_sad_epu8(acc, zero);
    __m128i lo128 = _mm256_castsi256_si128(sad);
    __m128i hi128 = _mm256_extracti128_si256(sad, 1);
    __m128i sum128 = _mm_add_epi64(lo128, hi128);
    __m128i total128 = _mm_add_epi64(sum128, _mm_srli_si128(sum128, 8));
    return (uint32_t)_mm_cvtsi128_si32(total128);
#elif !defined(HELIX_SIMD_ATOMIC_FALLBACK) && defined(HELIX_SIMD_SSE2)
    if (!HelixSimd_SpanDiffAndMark(seenWords, scannedWords, outDiff,
                                   outScanned)) {
        return 0U;
    }
    return HelixSimd_SpanPopcount16(outDiff);
#else
    uint32_t total = 0U;
    for (size_t i = 0; i < 16; i++) {
        uint64_t s = atomic_load_explicit(&seenWords[i], memory_order_acquire);
        uint64_t c = scannedWords[i];
        uint64_t d = s & ~c;
        uint64_t u = c | d;
        outDiff[i] = d;
        scannedWords[i] = u;
        outScanned[i] = u;
        if (d != 0ULL) {
            total += (uint32_t)HelixSwar_Popcount64(d);
        }
    }
    return total;
#endif
}

#if defined(HELIX_SIMD_SSE2) && !defined(__SSE4_2__) &&                        \
    (UINTPTR_MAX == UINT64_MAX)
// Pure baseline x86_64 SSE2 exact unsigned 64-bit `(v - base) < size` for 4
// pointer lanes without requiring `-msse4.2` (`pcmpgtq`) or `-mavx2`:
//   `a < b  <=>  (a_hi < b_hi) || (a_hi == b_hi && a_lo < b_lo)`
// Packs low/high 32-bit comparison results across two 128-bit vectors via
// `shufps` and extracts all 4 lane bits in a single branchless `movmskps`.
static inline uint32_t helixSse2CmpLtU64Mask4(__m128i diff01, __m128i diff23,
                                              __m128i limSigned,
                                              __m128i sign32) {
    __m128i d01 = _mm_xor_si128(diff01, sign32);
    __m128i d23 = _mm_xor_si128(diff23, sign32);
    __m128i lt01 = _mm_cmpgt_epi32(limSigned, d01);
    __m128i eq01 = _mm_cmpeq_epi32(limSigned, d01);
    __m128i lt23 = _mm_cmpgt_epi32(limSigned, d23);
    __m128i eq23 = _mm_cmpeq_epi32(limSigned, d23);
    __m128 flt01 = _mm_castsi128_ps(lt01);
    __m128 flt23 = _mm_castsi128_ps(lt23);
    __m128 loLt = _mm_shuffle_ps(flt01, flt23, _MM_SHUFFLE(2, 0, 2, 0));
    __m128 hiLt = _mm_shuffle_ps(flt01, flt23, _MM_SHUFFLE(3, 1, 3, 1));
    __m128 hiEq = _mm_shuffle_ps(_mm_castsi128_ps(eq01), _mm_castsi128_ps(eq23),
                                 _MM_SHUFFLE(3, 1, 3, 1));
    __m128 res = _mm_or_ps(hiLt, _mm_and_ps(hiEq, loLt));
    return (uint32_t)_mm_movemask_ps(res);
}
#endif

#if defined(HELIX_SIMD_NEON) &&                                                \
    (!defined(__BYTE_ORDER__) || (__BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__))
// Pure-register ARM64 NEON bitmask extraction via narrowing `vshrn` + single-
// cycle ARM64 repeating logical immediates (`0x0003...`, `0x0303...`,
// `0x000F...`), eliminating `.rodata` `vld1q` bit-weight table loads (L1d Load
// port contention) and non-zero cross-lane horizontal `vaddvq` reductions
// (retaining `vmaxvq` all-zero fast-skip on 8/16-lane kernels).
// Precondition: every input lane is all-0s (`0x00000000`) or all-1s
// (`0xFFFFFFFF`).
static inline uint32_t helixNeonBitmask4FromU32x4(uint32x4_t m) {
    uint64_t r = vget_lane_u64(
        vreinterpret_u64_u32(vshrn_n_u64(vreinterpretq_u64_u32(m), 31)), 0);
    r &= 0x0000000300000003ULL;
    return (uint32_t)(r | (r >> 30));
}

static inline uint32_t helixNeonBitmask8FromU32x4Pair(uint32x4_t m03,
                                                      uint32x4_t m47) {
    uint16x8_t h = helixNeonUzp1U16(vreinterpretq_u16_u32(m03),
                                    vreinterpretq_u16_u32(m47));
    uint64_t r = vget_lane_u64(
        vreinterpret_u64_u16(vshrn_n_u32(vreinterpretq_u32_u16(h), 15)), 0);
    r &= 0x0003000300030003ULL;
    r |= r >> 14;
    return (uint32_t)((r & 0x0FULL) | ((r >> 28) & 0xF0ULL));
}

static inline uint32_t helixNeonBitmask16FromU32x4Quad(uint32x4_t m0,
                                                       uint32x4_t m1,
                                                       uint32x4_t m2,
                                                       uint32x4_t m3) {
    uint16x8_t p07 =
        helixNeonUzp1U16(vreinterpretq_u16_u32(m0), vreinterpretq_u16_u32(m1));
    uint16x8_t p8F =
        helixNeonUzp1U16(vreinterpretq_u16_u32(m2), vreinterpretq_u16_u32(m3));
    uint8x16_t b =
        helixNeonUzp1U8(vreinterpretq_u8_u16(p07), vreinterpretq_u8_u16(p8F));
    uint64_t r = vget_lane_u64(
        vreinterpret_u64_u8(vshrn_n_u16(vreinterpretq_u16_u8(b), 7)), 0);
    r &= 0x0303030303030303ULL;
    r |= r >> 6;
    r &= 0x000F000F000F000FULL;
    r |= r >> 12;
    return (uint32_t)((r & 0xFFULL) | ((r >> 24) & 0xFF00ULL));
}
#endif

// 4-wide reference slot filter: returns a 4-bit mask where bit `k` is 1 iff
// `vals[k] != 0 && (vals[k] - heapBase) < heapSize`. Assumes `heapBase > 0`.
static inline uint32_t HelixSimd_InHeapMask4(const uintptr_t vals[4],
                                             uintptr_t heapBase,
                                             size_t heapSize) {
#if defined(HELIX_SIMD_NEON_AARCH64) && (UINTPTR_MAX == UINT64_MAX)
    uint64x2_t v01 = vld1q_u64((const uint64_t *)&vals[0]);
    uint64x2_t v23 = vld1q_u64((const uint64_t *)&vals[2]);
    uint64x2_t baseV = vdupq_n_u64((uint64_t)heapBase);
    uint64x2_t sizeV = vdupq_n_u64((uint64_t)heapSize);
    uint64x2_t m01 = vcltq_u64(vsubq_u64(v01, baseV), sizeV);
    uint64x2_t m23 = vcltq_u64(vsubq_u64(v23, baseV), sizeV);
    uint32x4_t packed =
        vuzp1q_u32(vreinterpretq_u32_u64(m01), vreinterpretq_u32_u64(m23));
#if !defined(__BYTE_ORDER__) || (__BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__)
    return helixNeonBitmask4FromU32x4(packed);
#else
    if (!helixNeonAnyNonZeroU32(packed)) {
        return 0U;
    }
    static const uint32_t kLaneBits[4] = {1U, 2U, 4U, 8U};
    return helixNeonAddvU32(vandq_u32(packed, vld1q_u32(kLaneBits)));
#endif
#elif defined(HELIX_SIMD_NEON) && (UINTPTR_MAX == UINT32_MAX)
    uint32x4_t v = vld1q_u32((const uint32_t *)vals);
    uint32x4_t baseV = vdupq_n_u32((uint32_t)heapBase);
    uint32x4_t sizeV = vdupq_n_u32((uint32_t)heapSize);
    uint32x4_t m = vcltq_u32(vsubq_u32(v, baseV), sizeV);
#if !defined(__BYTE_ORDER__) || (__BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__)
    return helixNeonBitmask4FromU32x4(m);
#else
    if (!helixNeonAnyNonZeroU32(m)) {
        return 0U;
    }
    static const uint32_t kLaneBits[4] = {1U, 2U, 4U, 8U};
    return helixNeonAddvU32(vandq_u32(m, vld1q_u32(kLaneBits)));
#endif
#elif defined(HELIX_SIMD_AVX2) && (UINTPTR_MAX == UINT64_MAX)
    __m256i v = _mm256_loadu_si256((const __m256i *)vals);
    const uint64_t signBit = 0x8000000000000000ULL;
    __m256i baseV = _mm256_set1_epi64x((long long)heapBase);
    __m256i signV = _mm256_set1_epi64x((long long)signBit);
    __m256i limV = _mm256_set1_epi64x((long long)(heapSize ^ signBit));
    __m256i diff = _mm256_xor_si256(_mm256_sub_epi64(v, baseV), signV);
    __m256i cmp = _mm256_cmpgt_epi64(limV, diff);
    return (uint32_t)_mm256_movemask_pd(_mm256_castsi256_pd(cmp));
#elif defined(HELIX_SIMD_SSE2) && defined(__SSE4_2__) &&                       \
    (UINTPTR_MAX == UINT64_MAX)
    __m128i v01 = _mm_loadu_si128((const __m128i *)&vals[0]);
    __m128i v23 = _mm_loadu_si128((const __m128i *)&vals[2]);
    const uint64_t signBit = 0x8000000000000000ULL;
    __m128i baseV = _mm_set1_epi64x((long long)heapBase);
    __m128i signV = _mm_set1_epi64x((long long)signBit);
    __m128i limV = _mm_set1_epi64x((long long)(heapSize ^ signBit));
    __m128i c01 =
        _mm_cmpgt_epi64(limV, _mm_xor_si128(_mm_sub_epi64(v01, baseV), signV));
    __m128i c23 =
        _mm_cmpgt_epi64(limV, _mm_xor_si128(_mm_sub_epi64(v23, baseV), signV));
    uint32_t m0 = (uint32_t)_mm_movemask_pd(_mm_castsi128_pd(c01));
    uint32_t m1 = (uint32_t)_mm_movemask_pd(_mm_castsi128_pd(c23));
    return m0 | (m1 << 2);
#elif defined(HELIX_SIMD_SSE2) && (UINTPTR_MAX == UINT64_MAX)
    __m128i v01 = _mm_loadu_si128((const __m128i *)&vals[0]);
    __m128i v23 = _mm_loadu_si128((const __m128i *)&vals[2]);
    __m128i baseV = _mm_set1_epi64x((long long)heapBase);
    __m128i sign32 = _mm_set1_epi32((int)0x80000000U);
    __m128i limSigned =
        _mm_set1_epi64x((long long)(heapSize ^ 0x8000000080000000ULL));
    return helixSse2CmpLtU64Mask4(_mm_sub_epi64(v01, baseV),
                                  _mm_sub_epi64(v23, baseV), limSigned, sign32);
#else
    return HelixSwar_InHeapMask4(vals, heapBase, heapSize);
#endif
}

// 4-wide 32-bit compressed reference filter: returns a 4-bit mask where bit `k`
// is 1 iff `HELIX_COMPRESSED_HEAP_MIN_ENC <= vals[k] <
// HELIX_COMPRESSED_HEAP_END_ENC` (i.e. non-null GC heap reference). Runs in a
// single 128-bit NEON / SSE2 register with zero base/size loads (2x fewer DRAM
// cache lines than wide 64-bit Object[] marking).
static inline uint32_t HelixSimd_InHeapMask4Compressed(const uint32_t vals[4]) {
    const uint32_t minEnc = HELIX_COMPRESSED_HEAP_MIN_ENC;
    const uint32_t limit =
        HELIX_COMPRESSED_HEAP_END_ENC - HELIX_COMPRESSED_HEAP_MIN_ENC;
#if defined(HELIX_SIMD_NEON)
    uint32x4_t v = vld1q_u32(vals);
    uint32x4_t base = vdupq_n_u32(minEnc);
    uint32x4_t lim = vdupq_n_u32(limit);
    uint32x4_t m = vcltq_u32(vsubq_u32(v, base), lim);
#if !defined(__BYTE_ORDER__) || (__BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__)
    return helixNeonBitmask4FromU32x4(m);
#else
    if (!helixNeonAnyNonZeroU32(m)) {
        return 0U;
    }
    static const uint32_t kLaneBits[4] = {1U, 2U, 4U, 8U};
    return helixNeonAddvU32(vandq_u32(m, vld1q_u32(kLaneBits)));
#endif
#elif defined(HELIX_SIMD_AVX2) || defined(HELIX_SIMD_SSE2)
    __m128i v = _mm_loadu_si128((const __m128i *)vals);
    const uint32_t signBit = 0x80000000U;
    __m128i base = _mm_set1_epi32((int)minEnc);
    __m128i signV = _mm_set1_epi32((int)signBit);
    __m128i limV = _mm_set1_epi32((int)(limit ^ signBit));
    __m128i diff = _mm_xor_si128(_mm_sub_epi32(v, base), signV);
    __m128i cmp = _mm_cmpgt_epi32(limV, diff);
    return (uint32_t)_mm_movemask_ps(_mm_castsi128_ps(cmp));
#else
    uint32_t mask = 0U;
    if ((vals[0] - minEnc) < limit)
        mask |= 1U;
    if ((vals[1] - minEnc) < limit)
        mask |= 2U;
    if ((vals[2] - minEnc) < limit)
        mask |= 4U;
    if ((vals[3] - minEnc) < limit)
        mask |= 8U;
    return mask;
#endif
}

// 16-wide full 64B cache-line 32-bit compressed reference FilterNil:
// returns a 16-bit mask where bit `k` is 1 iff `vals[k]` is an in-heap non-null
// compressed reference (`HELIX_COMPRESSED_HEAP_MIN_ENC <= vals[k] <
// HELIX_COMPRESSED_HEAP_END_ENC`). Processes 16 compressed refs (64 bytes) per
// cycle group:
//   - ARM64 NEON: 4 x uint32x4_t loads + zero-hit early exit (`vmaxvq_u32`) +
//     `vuzp1q_u16` narrowing bitmask extraction (0 cross-bank GPR transfers on
//     empty lines).
//   - x86_64 AVX2: 2 x __m256i loads + signed-biased `vpcmpgtd` + `vmovmskps`.
//   - x86_64 SSE2 / portable SWAR / TSan: exact 16-bit bitmask fallback.
static inline uint32_t
HelixSimd_InHeapMask16Compressed(const uint32_t vals[16]) {
    const uint32_t minEnc = HELIX_COMPRESSED_HEAP_MIN_ENC;
    const uint32_t limit =
        HELIX_COMPRESSED_HEAP_END_ENC - HELIX_COMPRESSED_HEAP_MIN_ENC;
#if defined(HELIX_SIMD_NEON)
    uint32x4_t v0 = vld1q_u32(vals + 0U);
    uint32x4_t v1 = vld1q_u32(vals + 4U);
    uint32x4_t v2 = vld1q_u32(vals + 8U);
    uint32x4_t v3 = vld1q_u32(vals + 12U);
    uint32x4_t base = vdupq_n_u32(minEnc);
    uint32x4_t lim = vdupq_n_u32(limit);
    uint32x4_t m0 = vcltq_u32(vsubq_u32(v0, base), lim);
    uint32x4_t m1 = vcltq_u32(vsubq_u32(v1, base), lim);
    uint32x4_t m2 = vcltq_u32(vsubq_u32(v2, base), lim);
    uint32x4_t m3 = vcltq_u32(vsubq_u32(v3, base), lim);
    uint32x4_t any = vorrq_u32(vorrq_u32(m0, m1), vorrq_u32(m2, m3));
    if (!helixNeonAnyNonZeroU32(any)) {
        return 0U;
    }
#if !defined(__BYTE_ORDER__) || (__BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__)
    return helixNeonBitmask16FromU32x4Quad(m0, m1, m2, m3);
#else
    static const uint16_t kBits07[8] = {1U, 2U, 4U, 8U, 16U, 32U, 64U, 128U};
    static const uint16_t kBits8F[8] = {256U,  512U,  1024U,  2048U,
                                        4096U, 8192U, 16384U, 32768U};
    uint16x8_t p07 =
        helixNeonUzp1U16(vreinterpretq_u16_u32(m0), vreinterpretq_u16_u32(m1));
    uint16x8_t p8F =
        helixNeonUzp1U16(vreinterpretq_u16_u32(m2), vreinterpretq_u16_u32(m3));
    uint16x8_t bits = vorrq_u16(vandq_u16(p07, vld1q_u16(kBits07)),
                                vandq_u16(p8F, vld1q_u16(kBits8F)));
    return helixNeonAddvU16(bits);
#endif
#elif defined(HELIX_SIMD_AVX2)
    __m256i v0 = _mm256_loadu_si256((const __m256i *)(vals + 0U));
    __m256i v1 = _mm256_loadu_si256((const __m256i *)(vals + 8U));
    const uint32_t signBit = 0x80000000U;
    __m256i base = _mm256_set1_epi32((int)minEnc);
    __m256i signV = _mm256_set1_epi32((int)signBit);
    __m256i limV = _mm256_set1_epi32((int)(limit ^ signBit));
    __m256i c0 = _mm256_cmpgt_epi32(
        limV, _mm256_xor_si256(_mm256_sub_epi32(v0, base), signV));
    __m256i c1 = _mm256_cmpgt_epi32(
        limV, _mm256_xor_si256(_mm256_sub_epi32(v1, base), signV));
    uint32_t m0 = (uint32_t)_mm256_movemask_ps(_mm256_castsi256_ps(c0));
    uint32_t m1 = (uint32_t)_mm256_movemask_ps(_mm256_castsi256_ps(c1));
    return m0 | (m1 << 8);
#elif defined(HELIX_SIMD_SSE2)
    (void)minEnc;
    (void)limit;
    uint32_t m0 = HelixSimd_InHeapMask4Compressed(vals + 0U);
    uint32_t m1 = HelixSimd_InHeapMask4Compressed(vals + 4U);
    uint32_t m2 = HelixSimd_InHeapMask4Compressed(vals + 8U);
    uint32_t m3 = HelixSimd_InHeapMask4Compressed(vals + 12U);
    return m0 | (m1 << 4) | (m2 << 8) | (m3 << 12);
#else
    uint32_t mask = 0U;
    for (uint32_t k = 0U; k < 16U; k++) {
        if ((vals[k] - minEnc) < limit) {
            mask |= (1U << k);
        }
    }
    return mask;
#endif
}

// Compact FilterNil + branchless decode of 16 compressed refs (one 64B cache
// line) into caller-provided `outPtrs` / `outSlotIndices`, returning the count
// of non-null in-heap references extracted (0..16).
static inline size_t HelixSimd_FilterHeapRefs16Compressed(
    const uint32_t vals[16], uintptr_t heapDecodeBase, uint32_t shift,
    uintptr_t *outPtrs, size_t *outSlotIndices, size_t baseSlotIdx) {
    uint32_t mask = HelixSimd_InHeapMask16Compressed(vals);
    size_t n = 0U;
    while (mask != 0U) {
        unsigned k = HelixSwar_Ctz32(mask);
        mask = HelixSwar_ClearLowestBit32(mask);
        outPtrs[n] = heapDecodeBase + ((uintptr_t)vals[k] << shift);
        outSlotIndices[n] = baseSlotIdx + (size_t)k;
        n++;
    }
    return n;
}

// 8-wide full cache-line (64-byte) conservative stack/slot filter: returns an
// 8-bit mask where bit `k` is 1 iff `(vals[k] - heapBase) < heapSize`.
// Rejects clean stack cache lines (the 90%+ common case of return addresses,
// frame pointers, and scalar locals) with a single SIMD zero-hit check and
// ZERO cross-bank SIMD->GPR lane transfers on ARM64 NEON.
static inline uint32_t HelixSimd_InHeapMask8(const uintptr_t vals[8],
                                             uintptr_t heapBase,
                                             size_t heapSize) {
#if defined(HELIX_SIMD_NEON_AARCH64) && (UINTPTR_MAX == UINT64_MAX)
    uint64x2_t v01 = vld1q_u64((const uint64_t *)&vals[0]);
    uint64x2_t v23 = vld1q_u64((const uint64_t *)&vals[2]);
    uint64x2_t v45 = vld1q_u64((const uint64_t *)&vals[4]);
    uint64x2_t v67 = vld1q_u64((const uint64_t *)&vals[6]);
    uint64x2_t baseV = vdupq_n_u64((uint64_t)heapBase);
    uint64x2_t sizeV = vdupq_n_u64((uint64_t)heapSize);
    uint64x2_t m01 = vcltq_u64(vsubq_u64(v01, baseV), sizeV);
    uint64x2_t m23 = vcltq_u64(vsubq_u64(v23, baseV), sizeV);
    uint64x2_t m45 = vcltq_u64(vsubq_u64(v45, baseV), sizeV);
    uint64x2_t m67 = vcltq_u64(vsubq_u64(v67, baseV), sizeV);
    uint64x2_t anyHit = vorrq_u64(vorrq_u64(m01, m23), vorrq_u64(m45, m67));
    if (!helixNeonAnyNonZeroU32(vreinterpretq_u32_u64(anyHit))) {
        return 0U;
    }
    uint32x4_t p03 =
        vuzp1q_u32(vreinterpretq_u32_u64(m01), vreinterpretq_u32_u64(m23));
    uint32x4_t p47 =
        vuzp1q_u32(vreinterpretq_u32_u64(m45), vreinterpretq_u32_u64(m67));
#if !defined(__BYTE_ORDER__) || (__BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__)
    return helixNeonBitmask8FromU32x4Pair(p03, p47);
#else
    static const uint32_t kBits03[4] = {1U, 2U, 4U, 8U};
    static const uint32_t kBits47[4] = {16U, 32U, 64U, 128U};
    uint32x4_t bits = vorrq_u32(vandq_u32(p03, vld1q_u32(kBits03)),
                                vandq_u32(p47, vld1q_u32(kBits47)));
    return helixNeonAddvU32(bits);
#endif
#elif defined(HELIX_SIMD_NEON) && (UINTPTR_MAX == UINT32_MAX)
    uint32x4_t v03 = vld1q_u32((const uint32_t *)&vals[0]);
    uint32x4_t v47 = vld1q_u32((const uint32_t *)&vals[4]);
    uint32x4_t baseV = vdupq_n_u32((uint32_t)heapBase);
    uint32x4_t sizeV = vdupq_n_u32((uint32_t)heapSize);
    uint32x4_t p03 = vcltq_u32(vsubq_u32(v03, baseV), sizeV);
    uint32x4_t p47 = vcltq_u32(vsubq_u32(v47, baseV), sizeV);
    if (!helixNeonAnyNonZeroU32(vorrq_u32(p03, p47))) {
        return 0U;
    }
#if !defined(__BYTE_ORDER__) || (__BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__)
    return helixNeonBitmask8FromU32x4Pair(p03, p47);
#else
    static const uint32_t kBits03[4] = {1U, 2U, 4U, 8U};
    static const uint32_t kBits47[4] = {16U, 32U, 64U, 128U};
    uint32x4_t bits = vorrq_u32(vandq_u32(p03, vld1q_u32(kBits03)),
                                vandq_u32(p47, vld1q_u32(kBits47)));
    return helixNeonAddvU32(bits);
#endif
#elif defined(HELIX_SIMD_AVX2) && (UINTPTR_MAX == UINT64_MAX)
    __m256i v03 = _mm256_loadu_si256((const __m256i *)&vals[0]);
    __m256i v47 = _mm256_loadu_si256((const __m256i *)&vals[4]);
    const uint64_t signBit = 0x8000000000000000ULL;
    __m256i baseV = _mm256_set1_epi64x((long long)heapBase);
    __m256i signV = _mm256_set1_epi64x((long long)signBit);
    __m256i limV = _mm256_set1_epi64x((long long)(heapSize ^ signBit));
    __m256i c03 = _mm256_cmpgt_epi64(
        limV, _mm256_xor_si256(_mm256_sub_epi64(v03, baseV), signV));
    __m256i c47 = _mm256_cmpgt_epi64(
        limV, _mm256_xor_si256(_mm256_sub_epi64(v47, baseV), signV));
    uint32_t m0 = (uint32_t)_mm256_movemask_pd(_mm256_castsi256_pd(c03));
    uint32_t m1 = (uint32_t)_mm256_movemask_pd(_mm256_castsi256_pd(c47));
    return m0 | (m1 << 4);
#elif defined(HELIX_SIMD_SSE2) && defined(__SSE4_2__) &&                       \
    (UINTPTR_MAX == UINT64_MAX)
    __m128i v01 = _mm_loadu_si128((const __m128i *)&vals[0]);
    __m128i v23 = _mm_loadu_si128((const __m128i *)&vals[2]);
    __m128i v45 = _mm_loadu_si128((const __m128i *)&vals[4]);
    __m128i v67 = _mm_loadu_si128((const __m128i *)&vals[6]);
    const uint64_t signBit = 0x8000000000000000ULL;
    __m128i baseV = _mm_set1_epi64x((long long)heapBase);
    __m128i signV = _mm_set1_epi64x((long long)signBit);
    __m128i limV = _mm_set1_epi64x((long long)(heapSize ^ signBit));
    __m128i c01 =
        _mm_cmpgt_epi64(limV, _mm_xor_si128(_mm_sub_epi64(v01, baseV), signV));
    __m128i c23 =
        _mm_cmpgt_epi64(limV, _mm_xor_si128(_mm_sub_epi64(v23, baseV), signV));
    __m128i c45 =
        _mm_cmpgt_epi64(limV, _mm_xor_si128(_mm_sub_epi64(v45, baseV), signV));
    __m128i c67 =
        _mm_cmpgt_epi64(limV, _mm_xor_si128(_mm_sub_epi64(v67, baseV), signV));
    uint32_t m0 = (uint32_t)_mm_movemask_pd(_mm_castsi128_pd(c01));
    uint32_t m1 = (uint32_t)_mm_movemask_pd(_mm_castsi128_pd(c23));
    uint32_t m2 = (uint32_t)_mm_movemask_pd(_mm_castsi128_pd(c45));
    uint32_t m3 = (uint32_t)_mm_movemask_pd(_mm_castsi128_pd(c67));
    return m0 | (m1 << 2) | (m2 << 4) | (m3 << 6);
#elif defined(HELIX_SIMD_SSE2) && (UINTPTR_MAX == UINT64_MAX)
    __m128i baseV = _mm_set1_epi64x((long long)heapBase);
    __m128i sign32 = _mm_set1_epi32((int)0x80000000U);
    __m128i limSigned =
        _mm_set1_epi64x((long long)(heapSize ^ 0x8000000080000000ULL));
    uint32_t m03 = helixSse2CmpLtU64Mask4(
        _mm_sub_epi64(_mm_loadu_si128((const __m128i *)&vals[0]), baseV),
        _mm_sub_epi64(_mm_loadu_si128((const __m128i *)&vals[2]), baseV),
        limSigned, sign32);
    uint32_t m47 = helixSse2CmpLtU64Mask4(
        _mm_sub_epi64(_mm_loadu_si128((const __m128i *)&vals[4]), baseV),
        _mm_sub_epi64(_mm_loadu_si128((const __m128i *)&vals[6]), baseV),
        limSigned, sign32);
    return m03 | (m47 << 4);
#else
    return HelixSwar_InHeapMask8(vals, heapBase, heapSize);
#endif
}

// Compact FilterNil + branchless extraction of 8 wide 64-bit refs (one 64B
// cache line) into caller-provided `outPtrs` / `outSlotIndices`, returning the
// count of non-null in-heap references extracted (0..8).
static inline size_t
HelixSimd_FilterHeapRefs8(const uintptr_t vals[8], uintptr_t heapBase,
                          size_t heapSize, uintptr_t *outPtrs,
                          size_t *outSlotIndices, size_t baseSlotIdx) {
    uint32_t mask = HelixSimd_InHeapMask8(vals, heapBase, heapSize);
    size_t n = 0U;
    while (mask != 0U) {
        unsigned k = HelixSwar_Ctz32(mask);
        mask = HelixSwar_ClearLowestBit32(mask);
        outPtrs[n] = vals[k];
        outSlotIndices[n] = baseSlotIdx + (size_t)k;
        n++;
    }
    return n;
}

// Unified 8-wide 64B cache-line SIMD + streaming prefetch + 4-wide tail +
// scalar tail scanner over word-aligned conservative memory ranges. Expands
// inline to hoist loop-invariant SIMD vectors out of the loop; note that
// `NO_SANITIZE` on a caller does NOT suppress Clang/ASan from rewriting
// `__builtin_memcpy` into `__asan_memcpy()`, so under ASan builds this macro
// loads candidate words via `HELIX_NOSAN_LOAD_WORDS` (volatile raw loads with
// zero shadow-memory checks on adjacent stack redzones, and zero codegen change
// in non-ASan builds).
// Contract for `body`: `continue` cleanly skips the current candidate word;
// do NOT use `break` or unparenthesized top-level commas inside `body`.
#define HELIX_SIMD_FOR_EACH_HEAP_WORD(curPtr, endPtr, heapBaseExpr,            \
                                      heapSpanExpr, wordVar, body)             \
    do {                                                                       \
        uint8_t *_helixCur = (curPtr);                                         \
        uint8_t *const _helixEnd = (endPtr);                                   \
        const uintptr_t _helixBase = (heapBaseExpr);                           \
        const size_t _helixSpan = (heapSpanExpr);                              \
        if (_helixCur < _helixEnd) {                                           \
            while ((size_t)(_helixEnd - _helixCur) >=                          \
                   8U * sizeof(uintptr_t)) {                                   \
                if ((size_t)(_helixEnd - _helixCur) > 256U) {                  \
                    HelixSwar_PrefetchReadNT(_helixCur + 256U);                \
                }                                                              \
                uintptr_t _helixVals[8];                                       \
                HELIX_NOSAN_LOAD_WORDS(_helixVals, _helixCur, 8U);             \
                uint32_t _helixMask =                                          \
                    HelixSimd_InHeapMask8(_helixVals, _helixBase, _helixSpan); \
                while (_helixMask != 0U) {                                     \
                    unsigned _helixLane = HelixSwar_Ctz32(_helixMask);         \
                    _helixMask = HelixSwar_ClearLowestBit32(_helixMask);       \
                    uintptr_t wordVar = _helixVals[_helixLane];                \
                    body                                                       \
                }                                                              \
                _helixCur += 8U * sizeof(uintptr_t);                           \
            }                                                                  \
            if ((size_t)(_helixEnd - _helixCur) >= 4U * sizeof(uintptr_t)) {   \
                uintptr_t _helixVals[4];                                       \
                HELIX_NOSAN_LOAD_WORDS(_helixVals, _helixCur, 4U);             \
                uint32_t _helixMask =                                          \
                    HelixSimd_InHeapMask4(_helixVals, _helixBase, _helixSpan); \
                while (_helixMask != 0U) {                                     \
                    unsigned _helixLane = HelixSwar_Ctz32(_helixMask);         \
                    _helixMask = HelixSwar_ClearLowestBit32(_helixMask);       \
                    uintptr_t wordVar = _helixVals[_helixLane];                \
                    body                                                       \
                }                                                              \
                _helixCur += 4U * sizeof(uintptr_t);                           \
            }                                                                  \
            for (; _helixCur < _helixEnd; _helixCur += sizeof(uintptr_t)) {    \
                uintptr_t wordVar;                                             \
                HELIX_NOSAN_LOAD_WORDS(&wordVar, _helixCur, 1U);               \
                if ((wordVar - _helixBase) < _helixSpan) {                     \
                    body                                                       \
                }                                                              \
            }                                                                  \
        }                                                                      \
    } while (0)

static inline size_t helixSwarFirstNonZeroByte(uint64_t w) {
    return HelixSwar_FirstNonZeroByte64(w);
}

#if defined(HELIX_SIMD_NEON) &&                                                \
    (!defined(__BYTE_ORDER__) || (__BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__))
// Extract exact byte offset [0..15] of the first non-zero lane directly from a
// non-zero NEON 16-byte vector via `vshrn_n_u16` nibble packing (zero memory
// re-loads and zero scalar loop).
static inline size_t helixNeonFirstNonZero16(uint8x16_t v) {
    uint8x16_t nz = vtstq_u8(v, v);
    uint8x8_t nib = vshrn_n_u16(vreinterpretq_u16_u8(nz), 4);
    uint64_t bits = vget_lane_u64(vreinterpret_u64_u8(nib), 0);
    return (size_t)(HelixSwar_Ctz64(bits) >> 2);
}
#endif

// Return the smallest index `i` in `[start, end)` where `cards[i] != 0`, or
// `end` if the entire range is clean. Uses 64-byte (full cache-line) SIMD
// clean-card skipping plus direct vector-register bitmask extraction.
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
        if (helixNeonAnyNonZeroU32(vreinterpretq_u32_u8(any))) {
#if !defined(__BYTE_ORDER__) || (__BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__)
            if (helixNeonAnyNonZeroU32(vreinterpretq_u32_u8(v0)))
                return c + helixNeonFirstNonZero16(v0);
            if (helixNeonAnyNonZeroU32(vreinterpretq_u32_u8(v1)))
                return c + 16U + helixNeonFirstNonZero16(v1);
            if (helixNeonAnyNonZeroU32(vreinterpretq_u32_u8(v2)))
                return c + 32U + helixNeonFirstNonZero16(v2);
            return c + 48U + helixNeonFirstNonZero16(v3);
#else
            break;
#endif
        }
        c += 64U;
    }
    while (c + 16U <= end) {
        uint8x16_t v = vld1q_u8(cards + c);
        if (helixNeonAnyNonZeroU32(vreinterpretq_u32_u8(v))) {
#if !defined(__BYTE_ORDER__) || (__BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__)
            return c + helixNeonFirstNonZero16(v);
#else
            break;
#endif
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
        HELIX_SWAR_MEMCPY(&w, cards + c, sizeof(uint64_t));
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

// Count up to `cap` non-zero (dirty) cards in `[start, end)` of a card table
// that may be concurrently written by mutators. Uses 64B NEON/AVX2/SSE2 vector
// scans on production targets (block-granular early exit within `[start, end)`)
// and C11 relaxed atomic byte loads under TSan (`HELIX_SIMD_TSAN`) so off-STW
// mutation frequency sampling is 100% TSan race-free.
static inline uint32_t HelixSimd_SampleDirtyCardsCapped(const uint8_t *cards,
                                                        size_t start,
                                                        size_t end,
                                                        uint32_t cap) {
    if (cap == 0U || start >= end) {
        return 0U;
    }
    uint32_t hits = 0U;
#if defined(HELIX_SIMD_TSAN)
    for (size_t c = start; c < end; c++) {
        if (atomic_load_explicit((const _Atomic(uint8_t) *)&cards[c],
                                 memory_order_relaxed) != 0U) {
            hits++;
            if (hits >= cap) {
                break;
            }
        }
    }
#else
    size_t c = start;
    while (c < end && hits < cap) {
        c = HelixSimd_FindNextDirtyCard(cards, c, end);
        if (c >= end) {
            break;
        }
        hits++;
        c++;
    }
#endif
    return hits;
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
        if (helixNeonAnyNonZeroU32(vreinterpretq_u32_u8(any))) {
#if !defined(__BYTE_ORDER__) || (__BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__)
            if (helixNeonAnyNonZeroU32(vreinterpretq_u32_u8(u0)))
                return c + helixNeonFirstNonZero16(u0);
            if (helixNeonAnyNonZeroU32(vreinterpretq_u32_u8(u1)))
                return c + 16U + helixNeonFirstNonZero16(u1);
            if (helixNeonAnyNonZeroU32(vreinterpretq_u32_u8(u2)))
                return c + 32U + helixNeonFirstNonZero16(u2);
            return c + 48U + helixNeonFirstNonZero16(u3);
#else
            break;
#endif
        }
        c += 64U;
    }
    while (c + 16U <= end) {
        uint8x16_t u = vorrq_u8(vld1q_u8(a + c), vld1q_u8(b + c));
        if (helixNeonAnyNonZeroU32(vreinterpretq_u32_u8(u))) {
#if !defined(__BYTE_ORDER__) || (__BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__)
            return c + helixNeonFirstNonZero16(u);
#else
            break;
#endif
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
        HELIX_SWAR_MEMCPY(&wa, a + c, sizeof(uint64_t));
        HELIX_SWAR_MEMCPY(&wb, b + c, sizeof(uint64_t));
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
        if (helixNeonAnyNonZeroU32(vreinterpretq_u32_u8(any))) {
#if !defined(__BYTE_ORDER__) || (__BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__)
            if (helixNeonAnyNonZeroU32(vreinterpretq_u32_u8(u0)))
                return c + helixNeonFirstNonZero16(u0);
            if (helixNeonAnyNonZeroU32(vreinterpretq_u32_u8(u1)))
                return c + 16U + helixNeonFirstNonZero16(u1);
            if (helixNeonAnyNonZeroU32(vreinterpretq_u32_u8(u2)))
                return c + 32U + helixNeonFirstNonZero16(u2);
            return c + 48U + helixNeonFirstNonZero16(u3);
#else
            break;
#endif
        }
        c += 64U;
    }
    while (c + 16U <= end) {
        uint8x16_t u = vorrq_u8(vorrq_u8(vld1q_u8(a + c), vld1q_u8(b + c)),
                                vld1q_u8(d + c));
        if (helixNeonAnyNonZeroU32(vreinterpretq_u32_u8(u))) {
#if !defined(__BYTE_ORDER__) || (__BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__)
            return c + helixNeonFirstNonZero16(u);
#else
            break;
#endif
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
        HELIX_SWAR_MEMCPY(&wa, a + c, sizeof(uint64_t));
        HELIX_SWAR_MEMCPY(&wb, b + c, sizeof(uint64_t));
        HELIX_SWAR_MEMCPY(&wd, d + c, sizeof(uint64_t));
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

// Phase 4.3 `workerOldUpdateRefs` 64-card (full 64B cache-line) Delta-to-RSet
// SIMD dirty mask: returns a 64-bit mask where bit `k` is 1 iff
// `snap[k] == HELIX_CARD_DIRTY (1) || delta[k] != HELIX_CARD_CLEAN (0)`.
// Replaces 64 per-byte `ldarb` atomic loads on ARM64 with 4x 128-bit NEON
// loads (~6 cycles on the 98% clean-slice case) + a single post-load acquire
// fence strictly when non-zero (synchronizing with release card writes from
// concurrent late copies).
// Single-table 64-card (full 64B cache-line = 32 KiB heap) `HELIX_CARD_DIRTY`
// SIMD bitmask for Phase 4.3 `workerOldUpdateRefs` when
// `oldGroupDeltaBundleSnap` proves `oldGroupDeltaSnap[c..c+63]` is all-zero
// (eliminating 100% of cold delta-table DRAM loads on 196 GiB+ heaps). Returns
// a 64-bit mask where bit `k` is 1 iff `snap[k] == HELIX_CARD_DIRTY (1)`.
static inline uint64_t HelixSimd_SnapDirtyMask64(const uint8_t *snap) {
#if defined(HELIX_SIMD_NEON) &&                                                \
    (!defined(__BYTE_ORDER__) || (__BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__))
    uint8x16_t vOne = vdupq_n_u8(HELIX_CARD_DIRTY);
    uint8x16_t m0 = vceqq_u8(vld1q_u8(snap + 0U), vOne);
    uint8x16_t m1 = vceqq_u8(vld1q_u8(snap + 16U), vOne);
    uint8x16_t m2 = vceqq_u8(vld1q_u8(snap + 32U), vOne);
    uint8x16_t m3 = vceqq_u8(vld1q_u8(snap + 48U), vOne);
    uint8x16_t any = vorrq_u8(vorrq_u8(m0, m1), vorrq_u8(m2, m3));
    if (!helixNeonAnyNonZeroU32(vreinterpretq_u32_u8(any))) {
        return 0ULL;
    }
    atomic_thread_fence(memory_order_acquire);
    static const uint8_t kBitPos[16] = {1U, 2U, 4U, 8U, 16U, 32U, 64U, 128U,
                                        1U, 2U, 4U, 8U, 16U, 32U, 64U, 128U};
    uint8x16_t bp = vld1q_u8(kBitPos);
    uint8x16_t p01 = helixNeonPaddU8(vandq_u8(m0, bp), vandq_u8(m1, bp));
    uint8x16_t p23 = helixNeonPaddU8(vandq_u8(m2, bp), vandq_u8(m3, bp));
    uint8x16_t q0 = helixNeonPaddU8(p01, p23);
    uint8x16_t r0 = helixNeonPaddU8(q0, q0);
    return vgetq_lane_u64(vreinterpretq_u64_u8(r0), 0);
#elif defined(HELIX_SIMD_AVX2)
    __m256i vOne = _mm256_set1_epi8((char)HELIX_CARD_DIRTY);
    __m256i s0 = _mm256_loadu_si256((const __m256i *)(snap + 0U));
    __m256i s1 = _mm256_loadu_si256((const __m256i *)(snap + 32U));
    uint32_t k0 = (uint32_t)_mm256_movemask_epi8(_mm256_cmpeq_epi8(s0, vOne));
    uint32_t k1 = (uint32_t)_mm256_movemask_epi8(_mm256_cmpeq_epi8(s1, vOne));
    uint64_t mask = (uint64_t)k0 | ((uint64_t)k1 << 32);
    if (mask != 0ULL) {
        atomic_thread_fence(memory_order_acquire);
    }
    return mask;
#elif defined(HELIX_SIMD_SSE2)
    __m128i vOne = _mm_set1_epi8((char)HELIX_CARD_DIRTY);
    uint64_t mask = 0ULL;
    for (uint32_t chunk = 0U; chunk < 4U; chunk++) {
        size_t off = (size_t)chunk * 16U;
        __m128i s = _mm_loadu_si128((const __m128i *)(snap + off));
        uint32_t km =
            ((uint32_t)_mm_movemask_epi8(_mm_cmpeq_epi8(s, vOne))) & 0xFFFFU;
        mask |= ((uint64_t)km) << (chunk * 16U);
    }
    if (mask != 0ULL) {
        atomic_thread_fence(memory_order_acquire);
    }
    return mask;
#elif !defined(HELIX_SIMD_TSAN) || defined(__CPROVER__)
    uint64_t s0 = HelixSwar_LoadLE64(snap + 0U);
    uint64_t s1 = HelixSwar_LoadLE64(snap + 8U);
    uint64_t s2 = HelixSwar_LoadLE64(snap + 16U);
    uint64_t s3 = HelixSwar_LoadLE64(snap + 24U);
    uint64_t s4 = HelixSwar_LoadLE64(snap + 32U);
    uint64_t s5 = HelixSwar_LoadLE64(snap + 40U);
    uint64_t s6 = HelixSwar_LoadLE64(snap + 48U);
    uint64_t s7 = HelixSwar_LoadLE64(snap + 56U);
    if (((s0 | s1) | (s2 | s3) | (s4 | s5) | (s6 | s7)) == 0ULL) {
        return 0ULL;
    }
    uint64_t mask = ((uint64_t)HelixSwar_ByteEq1Mask64(s0)) |
                    ((uint64_t)HelixSwar_ByteEq1Mask64(s1) << 8U) |
                    ((uint64_t)HelixSwar_ByteEq1Mask64(s2) << 16U) |
                    ((uint64_t)HelixSwar_ByteEq1Mask64(s3) << 24U) |
                    ((uint64_t)HelixSwar_ByteEq1Mask64(s4) << 32U) |
                    ((uint64_t)HelixSwar_ByteEq1Mask64(s5) << 40U) |
                    ((uint64_t)HelixSwar_ByteEq1Mask64(s6) << 48U) |
                    ((uint64_t)HelixSwar_ByteEq1Mask64(s7) << 56U);
    if (mask != 0ULL) {
        atomic_thread_fence(memory_order_acquire);
    }
    return mask;
#else
    uint64_t mask = 0ULL;
    for (uint32_t k = 0U; k < 64U; k++) {
        uint8_t sv = atomic_load_explicit((const _Atomic(uint8_t) *)&snap[k],
                                          memory_order_acquire);
        if (sv == HELIX_CARD_DIRTY) {
            mask |= (1ULL << k);
        }
    }
    return mask;
#endif
}

static inline uint64_t HelixSimd_DeltaDirtyMask64(const uint8_t *snap,
                                                  const uint8_t *delta) {
#if defined(HELIX_SIMD_NEON) &&                                                \
    (!defined(__BYTE_ORDER__) || (__BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__))
    uint8x16_t vOne = vdupq_n_u8(HELIX_CARD_DIRTY);
    uint8x16_t d0 = vld1q_u8(delta + 0U);
    uint8x16_t d1 = vld1q_u8(delta + 16U);
    uint8x16_t d2 = vld1q_u8(delta + 32U);
    uint8x16_t d3 = vld1q_u8(delta + 48U);
    uint8x16_t m0 =
        vorrq_u8(vceqq_u8(vld1q_u8(snap + 0U), vOne), vtstq_u8(d0, d0));
    uint8x16_t m1 =
        vorrq_u8(vceqq_u8(vld1q_u8(snap + 16U), vOne), vtstq_u8(d1, d1));
    uint8x16_t m2 =
        vorrq_u8(vceqq_u8(vld1q_u8(snap + 32U), vOne), vtstq_u8(d2, d2));
    uint8x16_t m3 =
        vorrq_u8(vceqq_u8(vld1q_u8(snap + 48U), vOne), vtstq_u8(d3, d3));
    uint8x16_t any = vorrq_u8(vorrq_u8(m0, m1), vorrq_u8(m2, m3));
    if (!helixNeonAnyNonZeroU32(vreinterpretq_u32_u8(any))) {
        return 0ULL;
    }
    atomic_thread_fence(memory_order_acquire);
    static const uint8_t kBitPos[16] = {1U, 2U, 4U, 8U, 16U, 32U, 64U, 128U,
                                        1U, 2U, 4U, 8U, 16U, 32U, 64U, 128U};
    uint8x16_t bp = vld1q_u8(kBitPos);
    uint8x16_t p01 = helixNeonPaddU8(vandq_u8(m0, bp), vandq_u8(m1, bp));
    uint8x16_t p23 = helixNeonPaddU8(vandq_u8(m2, bp), vandq_u8(m3, bp));
    uint8x16_t q0 = helixNeonPaddU8(p01, p23);
    uint8x16_t r0 = helixNeonPaddU8(q0, q0);
    return vgetq_lane_u64(vreinterpretq_u64_u8(r0), 0);
#elif defined(HELIX_SIMD_AVX2)
    __m256i vOne = _mm256_set1_epi8((char)HELIX_CARD_DIRTY);
    __m256i vZero = _mm256_setzero_si256();
    __m256i s0 = _mm256_loadu_si256((const __m256i *)(snap + 0U));
    __m256i s1 = _mm256_loadu_si256((const __m256i *)(snap + 32U));
    __m256i d0 = _mm256_loadu_si256((const __m256i *)(delta + 0U));
    __m256i d1 = _mm256_loadu_si256((const __m256i *)(delta + 32U));
    uint32_t k0 = (uint32_t)_mm256_movemask_epi8(_mm256_cmpeq_epi8(s0, vOne)) |
                  ~(uint32_t)_mm256_movemask_epi8(_mm256_cmpeq_epi8(d0, vZero));
    uint32_t k1 = (uint32_t)_mm256_movemask_epi8(_mm256_cmpeq_epi8(s1, vOne)) |
                  ~(uint32_t)_mm256_movemask_epi8(_mm256_cmpeq_epi8(d1, vZero));
    uint64_t mask = (uint64_t)k0 | ((uint64_t)k1 << 32);
    if (mask != 0ULL) {
        atomic_thread_fence(memory_order_acquire);
    }
    return mask;
#elif defined(HELIX_SIMD_SSE2)
    __m128i vOne = _mm_set1_epi8((char)HELIX_CARD_DIRTY);
    __m128i vZero = _mm_setzero_si128();
    uint64_t mask = 0ULL;
    for (uint32_t chunk = 0U; chunk < 4U; chunk++) {
        size_t off = (size_t)chunk * 16U;
        __m128i s = _mm_loadu_si128((const __m128i *)(snap + off));
        __m128i d = _mm_loadu_si128((const __m128i *)(delta + off));
        uint32_t km =
            ((uint32_t)_mm_movemask_epi8(_mm_cmpeq_epi8(s, vOne)) |
             (~(uint32_t)_mm_movemask_epi8(_mm_cmpeq_epi8(d, vZero)))) &
            0xFFFFU;
        mask |= ((uint64_t)km) << (chunk * 16U);
    }
    if (mask != 0ULL) {
        atomic_thread_fence(memory_order_acquire);
    }
    return mask;
#elif !defined(HELIX_SIMD_TSAN) || defined(__CPROVER__)
    uint64_t s0 = HelixSwar_LoadLE64(snap + 0U);
    uint64_t s1 = HelixSwar_LoadLE64(snap + 8U);
    uint64_t s2 = HelixSwar_LoadLE64(snap + 16U);
    uint64_t s3 = HelixSwar_LoadLE64(snap + 24U);
    uint64_t s4 = HelixSwar_LoadLE64(snap + 32U);
    uint64_t s5 = HelixSwar_LoadLE64(snap + 40U);
    uint64_t s6 = HelixSwar_LoadLE64(snap + 48U);
    uint64_t s7 = HelixSwar_LoadLE64(snap + 56U);
    uint64_t d0 = HelixSwar_LoadLE64(delta + 0U);
    uint64_t d1 = HelixSwar_LoadLE64(delta + 8U);
    uint64_t d2 = HelixSwar_LoadLE64(delta + 16U);
    uint64_t d3 = HelixSwar_LoadLE64(delta + 24U);
    uint64_t d4 = HelixSwar_LoadLE64(delta + 32U);
    uint64_t d5 = HelixSwar_LoadLE64(delta + 40U);
    uint64_t d6 = HelixSwar_LoadLE64(delta + 48U);
    uint64_t d7 = HelixSwar_LoadLE64(delta + 56U);
    if ((((s0 | s1) | (s2 | s3) | (s4 | s5) | (s6 | s7)) |
         ((d0 | d1) | (d2 | d3) | (d4 | d5) | (d6 | d7))) == 0ULL) {
        return 0ULL;
    }
    uint64_t mask = ((uint64_t)(HelixSwar_ByteEq1Mask64(s0) |
                                HelixSwar_ByteNonZeroMask64(d0))) |
                    ((uint64_t)(HelixSwar_ByteEq1Mask64(s1) |
                                HelixSwar_ByteNonZeroMask64(d1))
                     << 8U) |
                    ((uint64_t)(HelixSwar_ByteEq1Mask64(s2) |
                                HelixSwar_ByteNonZeroMask64(d2))
                     << 16U) |
                    ((uint64_t)(HelixSwar_ByteEq1Mask64(s3) |
                                HelixSwar_ByteNonZeroMask64(d3))
                     << 24U) |
                    ((uint64_t)(HelixSwar_ByteEq1Mask64(s4) |
                                HelixSwar_ByteNonZeroMask64(d4))
                     << 32U) |
                    ((uint64_t)(HelixSwar_ByteEq1Mask64(s5) |
                                HelixSwar_ByteNonZeroMask64(d5))
                     << 40U) |
                    ((uint64_t)(HelixSwar_ByteEq1Mask64(s6) |
                                HelixSwar_ByteNonZeroMask64(d6))
                     << 48U) |
                    ((uint64_t)(HelixSwar_ByteEq1Mask64(s7) |
                                HelixSwar_ByteNonZeroMask64(d7))
                     << 56U);
    if (mask != 0ULL) {
        atomic_thread_fence(memory_order_acquire);
    }
    return mask;
#else
    uint64_t mask = 0ULL;
    for (uint32_t k = 0U; k < 64U; k++) {
        uint8_t sv = atomic_load_explicit((const _Atomic(uint8_t) *)&snap[k],
                                          memory_order_acquire);
        uint8_t dv = delta[k];
        if (sv == HELIX_CARD_DIRTY || dv != HELIX_CARD_CLEAN) {
            mask |= (1ULL << k);
        }
    }
    return mask;
#endif
}

// Phase 3 `workerOldBuildRSet` 16-entry (full 64B cache-line = 8 KiB heap)
// CRDT non-zero bitmask: returns a 16-bit mask where bit `k` is 1 iff
// `entries[k] != 0U`. Skips empty 8 KiB heap slices in 5 NEON / 3 AVX2 ops
// and visits only non-zero CRDT lanes via `ctz32`.
static inline uint32_t
HelixSimd_CrdtNonZeroMask16(const _Atomic(uint32_t) *entries) {
#if !defined(HELIX_SIMD_ATOMIC_FALLBACK) && defined(HELIX_SIMD_NEON)
    const uint32_t *e =
        (const uint32_t *)helixSimdLaunderAtomicRead((const void *)entries);
    uint32x4_t v0 = vld1q_u32(e + 0U);
    uint32x4_t v1 = vld1q_u32(e + 4U);
    uint32x4_t v2 = vld1q_u32(e + 8U);
    uint32x4_t v3 = vld1q_u32(e + 12U);
    uint32x4_t any = vorrq_u32(vorrq_u32(v0, v1), vorrq_u32(v2, v3));
    if (!helixNeonAnyNonZeroU32(any)) {
        return 0U;
    }
    uint32x4_t m0 = vtstq_u32(v0, v0);
    uint32x4_t m1 = vtstq_u32(v1, v1);
    uint32x4_t m2 = vtstq_u32(v2, v2);
    uint32x4_t m3 = vtstq_u32(v3, v3);
#if !defined(__BYTE_ORDER__) || (__BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__)
    return helixNeonBitmask16FromU32x4Quad(m0, m1, m2, m3);
#else
    static const uint16_t kBits07[8] = {1U, 2U, 4U, 8U, 16U, 32U, 64U, 128U};
    static const uint16_t kBits8F[8] = {256U,  512U,  1024U,  2048U,
                                        4096U, 8192U, 16384U, 32768U};
    uint16x8_t p07 =
        helixNeonUzp1U16(vreinterpretq_u16_u32(m0), vreinterpretq_u16_u32(m1));
    uint16x8_t p8F =
        helixNeonUzp1U16(vreinterpretq_u16_u32(m2), vreinterpretq_u16_u32(m3));
    uint16x8_t bits = vorrq_u16(vandq_u16(p07, vld1q_u16(kBits07)),
                                vandq_u16(p8F, vld1q_u16(kBits8F)));
    return helixNeonAddvU16(bits);
#endif
#elif !defined(HELIX_SIMD_ATOMIC_FALLBACK) && defined(HELIX_SIMD_AVX2)
    const uint32_t *e =
        (const uint32_t *)helixSimdLaunderAtomicRead((const void *)entries);
    __m256i v0 = helixSimdLoadu256(e + 0U);
    __m256i v1 = helixSimdLoadu256(e + 8U);
    __m256i any = _mm256_or_si256(v0, v1);
    if (_mm256_testz_si256(any, any) != 0) {
        return 0U;
    }
    __m256i zero = _mm256_setzero_si256();
    uint32_t m0 = (~(uint32_t)_mm256_movemask_ps(
                      _mm256_castsi256_ps(_mm256_cmpeq_epi32(v0, zero)))) &
                  0xFFU;
    uint32_t m1 = (~(uint32_t)_mm256_movemask_ps(
                      _mm256_castsi256_ps(_mm256_cmpeq_epi32(v1, zero)))) &
                  0xFFU;
    return m0 | (m1 << 8);
#elif !defined(HELIX_SIMD_ATOMIC_FALLBACK) && defined(HELIX_SIMD_SSE2)
    const uint32_t *e =
        (const uint32_t *)helixSimdLaunderAtomicRead((const void *)entries);
    __m128i v0 = helixSimdLoadu128(e + 0U);
    __m128i v1 = helixSimdLoadu128(e + 4U);
    __m128i v2 = helixSimdLoadu128(e + 8U);
    __m128i v3 = helixSimdLoadu128(e + 12U);
    __m128i any = _mm_or_si128(_mm_or_si128(v0, v1), _mm_or_si128(v2, v3));
    __m128i zero = _mm_setzero_si128();
    if (_mm_movemask_epi8(_mm_cmpeq_epi8(any, zero)) == 0xFFFF) {
        return 0U;
    }
    uint32_t m0 = (~(uint32_t)_mm_movemask_ps(
                      _mm_castsi128_ps(_mm_cmpeq_epi32(v0, zero)))) &
                  0xFU;
    uint32_t m1 = (~(uint32_t)_mm_movemask_ps(
                      _mm_castsi128_ps(_mm_cmpeq_epi32(v1, zero)))) &
                  0xFU;
    uint32_t m2 = (~(uint32_t)_mm_movemask_ps(
                      _mm_castsi128_ps(_mm_cmpeq_epi32(v2, zero)))) &
                  0xFU;
    uint32_t m3 = (~(uint32_t)_mm_movemask_ps(
                      _mm_castsi128_ps(_mm_cmpeq_epi32(v3, zero)))) &
                  0xFU;
    return m0 | (m1 << 4) | (m2 << 8) | (m3 << 12);
#else
    uint32_t mask = 0U;
    for (uint32_t k = 0U; k < 16U; k++) {
        if (atomic_load_explicit(&entries[k], memory_order_relaxed) != 0U) {
            mask |= (1U << k);
        }
    }
    return mask;
#endif
}

// 64-byte (8 x uint64_t = 512 bits = 4 KiB heap) SIMD all-zero bitmap line
// test for accelerating sparse `HelixBitmap_FindNextSet` / `FindPrevSet`
// (especially backward lookup across 256-512 KiB 4x Medium Super-Region
// objects and sparse 64 KiB Old evacuation chunks).
static inline bool HelixSimd_IsZeroWords8(const _Atomic(uint64_t) *words) {
#if !defined(HELIX_SIMD_ATOMIC_FALLBACK) && defined(HELIX_SIMD_NEON)
    const uint64_t *p =
        (const uint64_t *)helixSimdLaunderAtomicRead((const void *)words);
    uint64x2_t a0 = vorrq_u64(vld1q_u64(p + 0U), vld1q_u64(p + 2U));
    uint64x2_t a1 = vorrq_u64(vld1q_u64(p + 4U), vld1q_u64(p + 6U));
    atomic_signal_fence(memory_order_acq_rel);
    return !helixNeonAnyNonZeroU32(vreinterpretq_u32_u64(vorrq_u64(a0, a1)));
#elif !defined(HELIX_SIMD_ATOMIC_FALLBACK) && defined(HELIX_SIMD_AVX2)
    const uint64_t *p =
        (const uint64_t *)helixSimdLaunderAtomicRead((const void *)words);
    __m256i a =
        _mm256_or_si256(helixSimdLoadu256(p + 0U), helixSimdLoadu256(p + 4U));
    atomic_signal_fence(memory_order_acq_rel);
    return _mm256_testz_si256(a, a) != 0;
#elif !defined(HELIX_SIMD_ATOMIC_FALLBACK) && defined(HELIX_SIMD_SSE2)
    const uint64_t *p =
        (const uint64_t *)helixSimdLaunderAtomicRead((const void *)words);
    __m128i a0 =
        _mm_or_si128(helixSimdLoadu128(p + 0U), helixSimdLoadu128(p + 2U));
    __m128i a1 =
        _mm_or_si128(helixSimdLoadu128(p + 4U), helixSimdLoadu128(p + 6U));
    atomic_signal_fence(memory_order_acq_rel);
    __m128i any = _mm_or_si128(a0, a1);
    return _mm_movemask_epi8(_mm_cmpeq_epi8(any, _mm_setzero_si128())) ==
           0xFFFF;
#else
    for (size_t i = 0U; i < 8U; i++) {
        if (atomic_load_explicit(&words[i], memory_order_relaxed) != 0ULL) {
            return false;
        }
    }
    return true;
#endif
}

// 64-byte (8 x uint64_t = 512 granules = 4 KiB heap) dead-alloc word detector:
// returns an 8-bit mask where bit `k` is 1 iff
// `(allocWords[k] & ~liveWords[k]) != 0ULL`. Launders `_Atomic` pointer
// provenance across acquire/acq_rel single-thread compiler fences and uses
// `memcpy`-backed unaligned vector loads across NEON / AVX2 / pure SSE2 (LTO-
// safe, naturally 8B-aligned 64-bit word non-tearing on x86_64/AArch64, and
// caller re-loads via `atomic_load_explicit` + `atomic_fetch_and_explicit` on
// every positive bit `k`), falling back cleanly to `atomic_load_explicit`
// under TSan / MSan / UBSan / CBMC (`HELIX_SIMD_ATOMIC_FALLBACK`).
static inline uint32_t
HelixSimd_DeadAllocMask8(const _Atomic(uint64_t) *allocWords,
                         const _Atomic(uint64_t) *liveWords) {
#if !defined(HELIX_SIMD_ATOMIC_FALLBACK) && defined(HELIX_SIMD_NEON)
    const uint64_t *a =
        (const uint64_t *)helixSimdLaunderAtomicRead((const void *)allocWords);
    const uint64_t *l =
        (const uint64_t *)helixSimdLaunderAtomicRead((const void *)liveWords);
    uint64x2_t d01 = vbicq_u64(vld1q_u64(a + 0U), vld1q_u64(l + 0U));
    uint64x2_t d23 = vbicq_u64(vld1q_u64(a + 2U), vld1q_u64(l + 2U));
    uint64x2_t d45 = vbicq_u64(vld1q_u64(a + 4U), vld1q_u64(l + 4U));
    uint64x2_t d67 = vbicq_u64(vld1q_u64(a + 6U), vld1q_u64(l + 6U));
    atomic_signal_fence(memory_order_acq_rel);
    uint64x2_t any = vorrq_u64(vorrq_u64(d01, d23), vorrq_u64(d45, d67));
    if (!helixNeonAnyNonZeroU32(vreinterpretq_u32_u64(any))) {
        return 0U;
    }
    uint32x4_t m03 = helixNeonNonZeroMaskU64Pair(d01, d23);
    uint32x4_t m47 = helixNeonNonZeroMaskU64Pair(d45, d67);
#if !defined(__BYTE_ORDER__) || (__BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__)
    return helixNeonBitmask8FromU32x4Pair(m03, m47);
#else
    static const uint32_t kBits03[4] = {1U, 2U, 4U, 8U};
    static const uint32_t kBits47[4] = {16U, 32U, 64U, 128U};
    uint32x4_t bits = vorrq_u32(vandq_u32(m03, vld1q_u32(kBits03)),
                                vandq_u32(m47, vld1q_u32(kBits47)));
    return helixNeonAddvU32(bits);
#endif
#elif !defined(HELIX_SIMD_ATOMIC_FALLBACK) && defined(HELIX_SIMD_AVX2)
    const uint64_t *a =
        (const uint64_t *)helixSimdLaunderAtomicRead((const void *)allocWords);
    const uint64_t *l =
        (const uint64_t *)helixSimdLaunderAtomicRead((const void *)liveWords);
    __m256i d03 = _mm256_andnot_si256(helixSimdLoadu256(l + 0U),
                                      helixSimdLoadu256(a + 0U));
    __m256i d47 = _mm256_andnot_si256(helixSimdLoadu256(l + 4U),
                                      helixSimdLoadu256(a + 4U));
    atomic_signal_fence(memory_order_acq_rel);
    __m256i any = _mm256_or_si256(d03, d47);
    if (_mm256_testz_si256(any, any) != 0) {
        return 0U;
    }
    __m256i zero = _mm256_setzero_si256();
    uint32_t m0 = (~(uint32_t)_mm256_movemask_pd(
                      _mm256_castsi256_pd(_mm256_cmpeq_epi64(d03, zero)))) &
                  0xFU;
    uint32_t m1 = (~(uint32_t)_mm256_movemask_pd(
                      _mm256_castsi256_pd(_mm256_cmpeq_epi64(d47, zero)))) &
                  0xFU;
    return m0 | (m1 << 4);
#elif !defined(HELIX_SIMD_ATOMIC_FALLBACK) && defined(HELIX_SIMD_SSE2)
    const uint64_t *a =
        (const uint64_t *)helixSimdLaunderAtomicRead((const void *)allocWords);
    const uint64_t *l =
        (const uint64_t *)helixSimdLaunderAtomicRead((const void *)liveWords);
    __m128i d01 =
        _mm_andnot_si128(helixSimdLoadu128(l + 0U), helixSimdLoadu128(a + 0U));
    __m128i d23 =
        _mm_andnot_si128(helixSimdLoadu128(l + 2U), helixSimdLoadu128(a + 2U));
    __m128i d45 =
        _mm_andnot_si128(helixSimdLoadu128(l + 4U), helixSimdLoadu128(a + 4U));
    __m128i d67 =
        _mm_andnot_si128(helixSimdLoadu128(l + 6U), helixSimdLoadu128(a + 6U));
    atomic_signal_fence(memory_order_acq_rel);
    __m128i any = _mm_or_si128(_mm_or_si128(d01, d23), _mm_or_si128(d45, d67));
    __m128i zero = _mm_setzero_si128();
    if (_mm_movemask_epi8(_mm_cmpeq_epi8(any, zero)) == 0xFFFF) {
        return 0U;
    }
    __m128i f01 = _mm_or_si128(d01, _mm_srli_epi64(d01, 32));
    __m128i f23 = _mm_or_si128(d23, _mm_srli_epi64(d23, 32));
    __m128i f45 = _mm_or_si128(d45, _mm_srli_epi64(d45, 32));
    __m128i f67 = _mm_or_si128(d67, _mm_srli_epi64(d67, 32));
    __m128 p03 = _mm_shuffle_ps(_mm_castsi128_ps(f01), _mm_castsi128_ps(f23),
                                _MM_SHUFFLE(2, 0, 2, 0));
    __m128 p47 = _mm_shuffle_ps(_mm_castsi128_ps(f45), _mm_castsi128_ps(f67),
                                _MM_SHUFFLE(2, 0, 2, 0));
    uint32_t m0 = (~(uint32_t)_mm_movemask_ps(_mm_castsi128_ps(
                      _mm_cmpeq_epi32(_mm_castps_si128(p03), zero)))) &
                  0xFU;
    uint32_t m1 = (~(uint32_t)_mm_movemask_ps(_mm_castsi128_ps(
                      _mm_cmpeq_epi32(_mm_castps_si128(p47), zero)))) &
                  0xFU;
    return m0 | (m1 << 4);
#else
    uint32_t mask = 0U;
    for (uint32_t k = 0U; k < 8U; k++) {
        uint64_t a = atomic_load_explicit(&allocWords[k], memory_order_relaxed);
        if (a != 0ULL) {
            uint64_t l =
                atomic_load_explicit(&liveWords[k], memory_order_relaxed);
            if ((a & ~l) != 0ULL) {
                mask |= (1U << k);
            }
        }
    }
    return mask;
#endif
}

// Region-exclusive STW 64-byte (8 x uint64_t) `allocBitmap &= liveBitmap`:
// skips writeback completely if `(a & ~l) == 0` across all 8 words (preserving
// MESI Shared cache lines); otherwise writes `a & l` via `memcpy`-backed
// unaligned vector stores with zero locked RMW instructions.
static inline bool
HelixSimd_IntersectBitmap8STW(_Atomic(uint64_t) *allocWords,
                              const _Atomic(uint64_t) *liveWords) {
#if !defined(HELIX_SIMD_ATOMIC_FALLBACK) && defined(HELIX_SIMD_NEON)
    uint64_t *a = (uint64_t *)allocWords;
    const uint64_t *l = (const uint64_t *)liveWords;
    uint64x2_t a01 = vld1q_u64(a + 0U);
    uint64x2_t a23 = vld1q_u64(a + 2U);
    uint64x2_t a45 = vld1q_u64(a + 4U);
    uint64x2_t a67 = vld1q_u64(a + 6U);
    uint64x2_t l01 = vld1q_u64(l + 0U);
    uint64x2_t l23 = vld1q_u64(l + 2U);
    uint64x2_t l45 = vld1q_u64(l + 4U);
    uint64x2_t l67 = vld1q_u64(l + 6U);
    uint64x2_t d01 = vbicq_u64(a01, l01);
    uint64x2_t d23 = vbicq_u64(a23, l23);
    uint64x2_t d45 = vbicq_u64(a45, l45);
    uint64x2_t d67 = vbicq_u64(a67, l67);
    uint64x2_t any = vorrq_u64(vorrq_u64(d01, d23), vorrq_u64(d45, d67));
    if (!helixNeonAnyNonZeroU32(vreinterpretq_u32_u64(any))) {
        return false;
    }
    vst1q_u64(a + 0U, vandq_u64(a01, l01));
    vst1q_u64(a + 2U, vandq_u64(a23, l23));
    vst1q_u64(a + 4U, vandq_u64(a45, l45));
    vst1q_u64(a + 6U, vandq_u64(a67, l67));
    return true;
#elif !defined(HELIX_SIMD_ATOMIC_FALLBACK) && defined(HELIX_SIMD_AVX2)
    uint64_t *a = (uint64_t *)allocWords;
    const uint64_t *l = (const uint64_t *)liveWords;
    __m256i a03 = helixSimdLoadu256(a + 0U);
    __m256i a47 = helixSimdLoadu256(a + 4U);
    __m256i l03 = helixSimdLoadu256(l + 0U);
    __m256i l47 = helixSimdLoadu256(l + 4U);
    __m256i d03 = _mm256_andnot_si256(l03, a03);
    __m256i d47 = _mm256_andnot_si256(l47, a47);
    __m256i any = _mm256_or_si256(d03, d47);
    if (_mm256_testz_si256(any, any) != 0) {
        return false;
    }
    helixSimdStoreu256(a + 0U, _mm256_and_si256(a03, l03));
    helixSimdStoreu256(a + 4U, _mm256_and_si256(a47, l47));
    return true;
#elif !defined(HELIX_SIMD_ATOMIC_FALLBACK) && defined(HELIX_SIMD_SSE2)
    uint64_t *a = (uint64_t *)allocWords;
    const uint64_t *l = (const uint64_t *)liveWords;
    __m128i a01 = helixSimdLoadu128(a + 0U);
    __m128i a23 = helixSimdLoadu128(a + 2U);
    __m128i a45 = helixSimdLoadu128(a + 4U);
    __m128i a67 = helixSimdLoadu128(a + 6U);
    __m128i l01 = helixSimdLoadu128(l + 0U);
    __m128i l23 = helixSimdLoadu128(l + 2U);
    __m128i l45 = helixSimdLoadu128(l + 4U);
    __m128i l67 = helixSimdLoadu128(l + 6U);
    __m128i d01 = _mm_andnot_si128(l01, a01);
    __m128i d23 = _mm_andnot_si128(l23, a23);
    __m128i d45 = _mm_andnot_si128(l45, a45);
    __m128i d67 = _mm_andnot_si128(l67, a67);
    __m128i any = _mm_or_si128(_mm_or_si128(d01, d23), _mm_or_si128(d45, d67));
    if (_mm_movemask_epi8(_mm_cmpeq_epi8(any, _mm_setzero_si128())) == 0xFFFF) {
        return false;
    }
    helixSimdStoreu128(a + 0U, _mm_and_si128(a01, l01));
    helixSimdStoreu128(a + 2U, _mm_and_si128(a23, l23));
    helixSimdStoreu128(a + 4U, _mm_and_si128(a45, l45));
    helixSimdStoreu128(a + 6U, _mm_and_si128(a67, l67));
    return true;
#else
    bool changed = false;
    for (size_t k = 0U; k < 8U; k++) {
        uint64_t aw =
            atomic_load_explicit(&allocWords[k], memory_order_relaxed);
        uint64_t lw = atomic_load_explicit(&liveWords[k], memory_order_relaxed);
        uint64_t kept = aw & lw;
        if (kept != aw) {
            atomic_store_explicit(&allocWords[k], kept, memory_order_relaxed);
            changed = true;
        }
    }
    return changed;
#endif
}

static inline bool HelixSimd_ClearIfDirty64B(void *line64);

// Region-exclusive STW 64-byte (8 x uint64_t = 4 KiB heap) Finish-Young Phase
// F2a dual-bitmap pruner (`!conservativeKeep`):
//   - Fast path (99%+ of pinned Eden cache lines): when all 8 words of
//     `pinWords` are 0, skips storing `pinWords` completely and clears
//     `allocWords` (and optional `liveWordsOrNull`) via read-before-write
//     `HelixSimd_ClearIfDirty64B` (zero MESI RFOs on clean lines).
//   - Live path: clears `pinWords[0..7]`, updates `allocWords[0..7] = pinWords`
//     only if changed, intersects `liveWordsOrNull[0..7] &= pinWords` only if
//     any dead bit is present, and returns `true` (`anyLive`).
static inline bool
HelixSimd_PrunePinnedBitmap8STW(_Atomic(uint64_t) *pinWords,
                                _Atomic(uint64_t) *allocWords,
                                _Atomic(uint64_t) *liveWordsOrNull) {
#if !defined(HELIX_SIMD_ATOMIC_FALLBACK) && defined(HELIX_SIMD_NEON)
    uint64_t *p = (uint64_t *)pinWords;
    uint64x2_t p01 = vld1q_u64(p + 0U);
    uint64x2_t p23 = vld1q_u64(p + 2U);
    uint64x2_t p45 = vld1q_u64(p + 4U);
    uint64x2_t p67 = vld1q_u64(p + 6U);
    uint64x2_t pAny = vorrq_u64(vorrq_u64(p01, p23), vorrq_u64(p45, p67));
    if (!helixNeonAnyNonZeroU32(vreinterpretq_u32_u64(pAny))) {
        (void)HelixSimd_ClearIfDirty64B((void *)allocWords);
        if (liveWordsOrNull != NULL) {
            (void)HelixSimd_ClearIfDirty64B((void *)liveWordsOrNull);
        }
        return false;
    }
    uint64x2_t zero = vdupq_n_u64(0ULL);
    vst1q_u64(p + 0U, zero);
    vst1q_u64(p + 2U, zero);
    vst1q_u64(p + 4U, zero);
    vst1q_u64(p + 6U, zero);
    uint64_t *a = (uint64_t *)allocWords;
    uint64x2_t da01 = veorq_u64(vld1q_u64(a + 0U), p01);
    uint64x2_t da23 = veorq_u64(vld1q_u64(a + 2U), p23);
    uint64x2_t da45 = veorq_u64(vld1q_u64(a + 4U), p45);
    uint64x2_t da67 = veorq_u64(vld1q_u64(a + 6U), p67);
    if (helixNeonAnyNonZeroU32(vreinterpretq_u32_u64(
            vorrq_u64(vorrq_u64(da01, da23), vorrq_u64(da45, da67))))) {
        vst1q_u64(a + 0U, p01);
        vst1q_u64(a + 2U, p23);
        vst1q_u64(a + 4U, p45);
        vst1q_u64(a + 6U, p67);
    }
    if (liveWordsOrNull != NULL) {
        uint64_t *l = (uint64_t *)liveWordsOrNull;
        uint64x2_t l01 = vld1q_u64(l + 0U);
        uint64x2_t l23 = vld1q_u64(l + 2U);
        uint64x2_t l45 = vld1q_u64(l + 4U);
        uint64x2_t l67 = vld1q_u64(l + 6U);
        uint64x2_t dl =
            vorrq_u64(vorrq_u64(vbicq_u64(l01, p01), vbicq_u64(l23, p23)),
                      vorrq_u64(vbicq_u64(l45, p45), vbicq_u64(l67, p67)));
        if (helixNeonAnyNonZeroU32(vreinterpretq_u32_u64(dl))) {
            vst1q_u64(l + 0U, vandq_u64(l01, p01));
            vst1q_u64(l + 2U, vandq_u64(l23, p23));
            vst1q_u64(l + 4U, vandq_u64(l45, p45));
            vst1q_u64(l + 6U, vandq_u64(l67, p67));
        }
    }
    return true;
#elif !defined(HELIX_SIMD_ATOMIC_FALLBACK) && defined(HELIX_SIMD_AVX2)
    uint64_t *p = (uint64_t *)pinWords;
    __m256i p03 = helixSimdLoadu256(p + 0U);
    __m256i p47 = helixSimdLoadu256(p + 4U);
    __m256i pAny = _mm256_or_si256(p03, p47);
    if (_mm256_testz_si256(pAny, pAny) != 0) {
        (void)HelixSimd_ClearIfDirty64B((void *)allocWords);
        if (liveWordsOrNull != NULL) {
            (void)HelixSimd_ClearIfDirty64B((void *)liveWordsOrNull);
        }
        return false;
    }
    __m256i zero = _mm256_setzero_si256();
    helixSimdStoreu256(p + 0U, zero);
    helixSimdStoreu256(p + 4U, zero);
    uint64_t *a = (uint64_t *)allocWords;
    __m256i da =
        _mm256_or_si256(_mm256_xor_si256(helixSimdLoadu256(a + 0U), p03),
                        _mm256_xor_si256(helixSimdLoadu256(a + 4U), p47));
    if (_mm256_testz_si256(da, da) == 0) {
        helixSimdStoreu256(a + 0U, p03);
        helixSimdStoreu256(a + 4U, p47);
    }
    if (liveWordsOrNull != NULL) {
        uint64_t *l = (uint64_t *)liveWordsOrNull;
        __m256i l03 = helixSimdLoadu256(l + 0U);
        __m256i l47 = helixSimdLoadu256(l + 4U);
        __m256i dl = _mm256_or_si256(_mm256_andnot_si256(p03, l03),
                                     _mm256_andnot_si256(p47, l47));
        if (_mm256_testz_si256(dl, dl) == 0) {
            helixSimdStoreu256(l + 0U, _mm256_and_si256(l03, p03));
            helixSimdStoreu256(l + 4U, _mm256_and_si256(l47, p47));
        }
    }
    return true;
#elif !defined(HELIX_SIMD_ATOMIC_FALLBACK) && defined(HELIX_SIMD_SSE2)
    uint64_t *p = (uint64_t *)pinWords;
    __m128i zero = _mm_setzero_si128();
    __m128i p01 = helixSimdLoadu128(p + 0U);
    __m128i p23 = helixSimdLoadu128(p + 2U);
    __m128i p45 = helixSimdLoadu128(p + 4U);
    __m128i p67 = helixSimdLoadu128(p + 6U);
    __m128i pAny = _mm_or_si128(_mm_or_si128(p01, p23), _mm_or_si128(p45, p67));
    if (_mm_movemask_epi8(_mm_cmpeq_epi8(pAny, zero)) == 0xFFFF) {
        (void)HelixSimd_ClearIfDirty64B((void *)allocWords);
        if (liveWordsOrNull != NULL) {
            (void)HelixSimd_ClearIfDirty64B((void *)liveWordsOrNull);
        }
        return false;
    }
    helixSimdStoreu128(p + 0U, zero);
    helixSimdStoreu128(p + 2U, zero);
    helixSimdStoreu128(p + 4U, zero);
    helixSimdStoreu128(p + 6U, zero);
    uint64_t *a = (uint64_t *)allocWords;
    __m128i da = _mm_or_si128(
        _mm_or_si128(_mm_xor_si128(helixSimdLoadu128(a + 0U), p01),
                     _mm_xor_si128(helixSimdLoadu128(a + 2U), p23)),
        _mm_or_si128(_mm_xor_si128(helixSimdLoadu128(a + 4U), p45),
                     _mm_xor_si128(helixSimdLoadu128(a + 6U), p67)));
    if (_mm_movemask_epi8(_mm_cmpeq_epi8(da, zero)) != 0xFFFF) {
        helixSimdStoreu128(a + 0U, p01);
        helixSimdStoreu128(a + 2U, p23);
        helixSimdStoreu128(a + 4U, p45);
        helixSimdStoreu128(a + 6U, p67);
    }
    if (liveWordsOrNull != NULL) {
        uint64_t *l = (uint64_t *)liveWordsOrNull;
        __m128i l01 = helixSimdLoadu128(l + 0U);
        __m128i l23 = helixSimdLoadu128(l + 2U);
        __m128i l45 = helixSimdLoadu128(l + 4U);
        __m128i l67 = helixSimdLoadu128(l + 6U);
        __m128i dl = _mm_or_si128(_mm_or_si128(_mm_andnot_si128(p01, l01),
                                               _mm_andnot_si128(p23, l23)),
                                  _mm_or_si128(_mm_andnot_si128(p45, l45),
                                               _mm_andnot_si128(p67, l67)));
        if (_mm_movemask_epi8(_mm_cmpeq_epi8(dl, zero)) != 0xFFFF) {
            helixSimdStoreu128(l + 0U, _mm_and_si128(l01, p01));
            helixSimdStoreu128(l + 2U, _mm_and_si128(l23, p23));
            helixSimdStoreu128(l + 4U, _mm_and_si128(l45, p45));
            helixSimdStoreu128(l + 6U, _mm_and_si128(l67, p67));
        }
    }
    return true;
#else
    bool anyLive = false;
    for (size_t k = 0U; k < 8U; k++) {
        uint64_t liveW =
            atomic_load_explicit(&pinWords[k], memory_order_relaxed);
        if (liveW != 0ULL) {
            anyLive = true;
            atomic_store_explicit(&pinWords[k], 0ULL, memory_order_relaxed);
        }
        if (atomic_load_explicit(&allocWords[k], memory_order_relaxed) !=
            liveW) {
            atomic_store_explicit(&allocWords[k], liveW, memory_order_relaxed);
        }
        if (liveWordsOrNull != NULL) {
            uint64_t oldLiveW =
                atomic_load_explicit(&liveWordsOrNull[k], memory_order_relaxed);
            if ((oldLiveW & ~liveW) != 0ULL) {
                atomic_store_explicit(&liveWordsOrNull[k], oldLiveW & liveW,
                                      memory_order_relaxed);
            }
        }
    }
    return anyLive;
#endif
}

// SIMD 256-region (4 x uint64_t) aligned 4-region free-run finder for 4x
// Logical Medium Super-Regions (`hot` or `hot | cold` bitmap words). Returns
// bit offset in [0..252] (multiple of 4) of the lowest aligned 0b1111 nibble,
// or -1 if none of the 64 aligned 4-region slots are completely free.
static inline int HelixSimd_FindAlignedRun4In4Words(const uint64_t words[4]) {
#if defined(HELIX_SIMD_NEON)
    uint64x2_t v01 = vld1q_u64(words + 0U);
    uint64x2_t v23 = vld1q_u64(words + 2U);
    uint64x2_t nMask = vdupq_n_u64(0x1111111111111111ULL);
    uint64x2_t p01 = vandq_u64(v01, vshrq_n_u64(v01, 1));
    uint64x2_t p23 = vandq_u64(v23, vshrq_n_u64(v23, 1));
    uint64x2_t m01 = vandq_u64(vandq_u64(p01, vshrq_n_u64(p01, 2)), nMask);
    uint64x2_t m23 = vandq_u64(vandq_u64(p23, vshrq_n_u64(p23, 2)), nMask);
    if (!helixNeonAnyNonZeroU32(vreinterpretq_u32_u64(vorrq_u64(m01, m23)))) {
        return -1;
    }
    uint64_t lanes[4];
    vst1q_u64(lanes + 0U, m01);
    vst1q_u64(lanes + 2U, m23);
    for (int i = 0; i < 4; i++) {
        if (lanes[i] != 0ULL) {
            return (i << 6) + (int)HelixSwar_Ctz64(lanes[i]);
        }
    }
    return -1;
#elif defined(HELIX_SIMD_AVX2)
    __m256i v = _mm256_loadu_si256((const __m256i *)words);
    __m256i nMask = _mm256_set1_epi64x(0x1111111111111111LL);
    __m256i p = _mm256_and_si256(v, _mm256_srli_epi64(v, 1));
    __m256i m =
        _mm256_and_si256(_mm256_and_si256(p, _mm256_srli_epi64(p, 2)), nMask);
    if (_mm256_testz_si256(m, m) != 0) {
        return -1;
    }
    uint64_t lanes[4];
    _mm256_storeu_si256((__m256i *)lanes, m);
    for (int i = 0; i < 4; i++) {
        if (lanes[i] != 0ULL) {
            return (i << 6) + (int)HelixSwar_Ctz64(lanes[i]);
        }
    }
    return -1;
#elif defined(HELIX_SIMD_SSE2)
    __m128i v01 = _mm_loadu_si128((const __m128i *)(words + 0U));
    __m128i v23 = _mm_loadu_si128((const __m128i *)(words + 2U));
    __m128i nMask = _mm_set1_epi64x(0x1111111111111111LL);
    __m128i p01 = _mm_and_si128(v01, _mm_srli_epi64(v01, 1));
    __m128i p23 = _mm_and_si128(v23, _mm_srli_epi64(v23, 1));
    __m128i m01 =
        _mm_and_si128(_mm_and_si128(p01, _mm_srli_epi64(p01, 2)), nMask);
    __m128i m23 =
        _mm_and_si128(_mm_and_si128(p23, _mm_srli_epi64(p23, 2)), nMask);
    __m128i any = _mm_or_si128(m01, m23);
    if (_mm_movemask_epi8(_mm_cmpeq_epi8(any, _mm_setzero_si128())) == 0xFFFF) {
        return -1;
    }
    uint64_t lanes[4];
    _mm_storeu_si128((__m128i *)(lanes + 0U), m01);
    _mm_storeu_si128((__m128i *)(lanes + 2U), m23);
    for (int i = 0; i < 4; i++) {
        if (lanes[i] != 0ULL) {
            return (i << 6) + (int)HelixSwar_Ctz64(lanes[i]);
        }
    }
    return -1;
#else
    for (int i = 0; i < 4; i++) {
        uint64_t v = words[i];
        uint64_t p = v & (v >> 1);
        uint64_t m = p & (p >> 2) & 0x1111111111111111ULL;
        if (m != 0ULL) {
            return (i << 6) + (int)HelixSwar_Ctz64(m);
        }
    }
    return -1;
#endif
}

#if !defined(HELIX_SIMD_NEON) && !defined(HELIX_SIMD_AVX2) &&                  \
    !defined(HELIX_SIMD_SSE2)
static inline uint32_t helixSwarSketchHalveWord(uint8_t *wordPtr) {
    uint64_t w = HelixSwar_LoadLE64(wordPtr);
    uint32_t odd = HelixSwar_Popcount64(w & 0x1111111111111111ULL);
    w = (w >> 1) & 0x7777777777777777ULL;
    HelixSwar_StoreLE64(wordPtr, w);
    return odd;
}
#endif

// Hardware-SIMD 64-byte (128 x 4-bit counters) FrequencySketch aging kernel:
// halves every 4-bit nibble counter in `block[0..63]` in-place (`c >>= 1`,
// i.e., `b = (b >> 1) & 0x77`) and returns the exact count of odd nibbles
// across all 128 counters (`sum_i popcount(b_i & 0x11)`, range [0..128]) for
// depth-normalized, underflow-safe sample-count adjustment across aging resets.
//   - ARM64 NEON: 4 x 128-bit `vld1q_u8`/`vshrq_n_u8`/`vandq_u8`/`vst1q_u8` +
//     `vcntq_u8(vandq_u8(v, 0x11))` horizontal `vaddlvq_u8` (32 counters/inst).
//   - x86_64 AVX2: 2 x 256-bit `_mm256_srli_epi16` + `0x77` mask + 2-way
//     nibble-carry-free odd sum + `_mm256_sad_epu8` (64 counters/inst).
//   - x86_64 SSE2: 4 x 128-bit `_mm_srli_epi16` + `0x77` mask + 4-way
//     nibble-carry-free odd sum + `_mm_sad_epu8` (pure SSE2, no SSSE3).
//   - Portable SWAR / TSan / CBMC / 32-bit: 8 x unrolled strict-aliasing-safe
//     64-bit word shifts & popcounts (endian-independent, zero loop unwind).
static inline uint32_t HelixSimd_SketchHalve64B(uint8_t block[64]) {
#if defined(HELIX_SIMD_NEON)
    const uint8x16_t mask77 = vdupq_n_u8(0x77U);
    const uint8x16_t mask11 = vdupq_n_u8(0x11U);
    uint8x16_t v0 = vld1q_u8(block + 0U);
    uint8x16_t v1 = vld1q_u8(block + 16U);
    uint8x16_t v2 = vld1q_u8(block + 32U);
    uint8x16_t v3 = vld1q_u8(block + 48U);
    vst1q_u8(block + 0U, vandq_u8(vshrq_n_u8(v0, 1), mask77));
    vst1q_u8(block + 16U, vandq_u8(vshrq_n_u8(v1, 1), mask77));
    vst1q_u8(block + 32U, vandq_u8(vshrq_n_u8(v2, 1), mask77));
    vst1q_u8(block + 48U, vandq_u8(vshrq_n_u8(v3, 1), mask77));
    uint8x16_t c0 = vcntq_u8(vandq_u8(v0, mask11));
    uint8x16_t c1 = vcntq_u8(vandq_u8(v1, mask11));
    uint8x16_t c2 = vcntq_u8(vandq_u8(v2, mask11));
    uint8x16_t c3 = vcntq_u8(vandq_u8(v3, mask11));
    uint8x16_t sum = vaddq_u8(vaddq_u8(c0, c1), vaddq_u8(c2, c3));
    return helixNeonAddlvU8(sum);
#elif defined(HELIX_SIMD_AVX2)
    const __m256i mask77 = _mm256_set1_epi8(0x77);
    const __m256i mask11 = _mm256_set1_epi8(0x11);
    const __m256i mask0F = _mm256_set1_epi8(0x0F);
    const __m256i zero = _mm256_setzero_si256();
    __m256i v0 = _mm256_loadu_si256((const __m256i *)(block + 0U));
    __m256i v1 = _mm256_loadu_si256((const __m256i *)(block + 32U));
    _mm256_storeu_si256((__m256i *)(block + 0U),
                        _mm256_and_si256(_mm256_srli_epi16(v0, 1), mask77));
    _mm256_storeu_si256((__m256i *)(block + 32U),
                        _mm256_and_si256(_mm256_srli_epi16(v1, 1), mask77));
    // Sum masked odd-nibble bits across the two 32B vectors: each nibble holds
    // a value in [0..2] (<= 15), so low/high nibbles never carry or overflow.
    __m256i sum = _mm256_add_epi8(_mm256_and_si256(v0, mask11),
                                  _mm256_and_si256(v1, mask11));
    __m256i cnt =
        _mm256_add_epi8(_mm256_and_si256(sum, mask0F),
                        _mm256_and_si256(_mm256_srli_epi16(sum, 4), mask0F));
    __m256i sad = _mm256_sad_epu8(cnt, zero);
    __m128i lo128 = _mm256_castsi256_si128(sad);
    __m128i hi128 = _mm256_extracti128_si256(sad, 1);
    __m128i sum128 = _mm_add_epi64(lo128, hi128);
    __m128i total128 = _mm_add_epi64(sum128, _mm_srli_si128(sum128, 8));
    return (uint32_t)_mm_cvtsi128_si32(total128);
#elif defined(HELIX_SIMD_SSE2)
    const __m128i mask77 = _mm_set1_epi8(0x77);
    const __m128i mask11 = _mm_set1_epi8(0x11);
    const __m128i mask0F = _mm_set1_epi8(0x0F);
    const __m128i zero = _mm_setzero_si128();
    __m128i v0 = _mm_loadu_si128((const __m128i *)(block + 0U));
    __m128i v1 = _mm_loadu_si128((const __m128i *)(block + 16U));
    __m128i v2 = _mm_loadu_si128((const __m128i *)(block + 32U));
    __m128i v3 = _mm_loadu_si128((const __m128i *)(block + 48U));
    _mm_storeu_si128((__m128i *)(block + 0U),
                     _mm_and_si128(_mm_srli_epi16(v0, 1), mask77));
    _mm_storeu_si128((__m128i *)(block + 16U),
                     _mm_and_si128(_mm_srli_epi16(v1, 1), mask77));
    _mm_storeu_si128((__m128i *)(block + 32U),
                     _mm_and_si128(_mm_srli_epi16(v2, 1), mask77));
    _mm_storeu_si128((__m128i *)(block + 48U),
                     _mm_and_si128(_mm_srli_epi16(v3, 1), mask77));
    // Sum masked odd-nibble bits across the four 16B vectors: each nibble holds
    // a value in [0..4] (<= 15), so low/high nibbles never carry or overflow.
    __m128i s01 =
        _mm_add_epi8(_mm_and_si128(v0, mask11), _mm_and_si128(v1, mask11));
    __m128i s23 =
        _mm_add_epi8(_mm_and_si128(v2, mask11), _mm_and_si128(v3, mask11));
    __m128i sum = _mm_add_epi8(s01, s23);
    __m128i cnt = _mm_add_epi8(_mm_and_si128(sum, mask0F),
                               _mm_and_si128(_mm_srli_epi16(sum, 4), mask0F));
    __m128i sad = _mm_sad_epu8(cnt, zero);
    __m128i total = _mm_add_epi64(sad, _mm_srli_si128(sad, 8));
    return (uint32_t)_mm_cvtsi128_si32(total);
#else
    return helixSwarSketchHalveWord(block + 0U) +
           helixSwarSketchHalveWord(block + 8U) +
           helixSwarSketchHalveWord(block + 16U) +
           helixSwarSketchHalveWord(block + 24U) +
           helixSwarSketchHalveWord(block + 32U) +
           helixSwarSketchHalveWord(block + 40U) +
           helixSwarSketchHalveWord(block + 48U) +
           helixSwarSketchHalveWord(block + 56U);
#endif
}

// =============================================================================
// Multi-Platform 64-Bit Cyclic Hardware Bit-Scan Helpers
// (ARM64 ror+rbit+clz, x86_64 ror+tzcnt/bsf, MSVC _rotr64+_BitScanForward64,
//  and 32-bit ILP32 / Playdate Cortex-M7 / RISC-V / WASM portable fallback)
// =============================================================================

// Undefined-shift-safe 64-bit right rotation (`shift` reduced mod 64).
static inline uint64_t HelixSimd_Rotr64(uint64_t x, uint32_t shift) {
    uint32_t s = shift & 63U;
    return (x >> s) | (x << ((64U - s) & 63U));
}

// Undefined-shift-safe 64-bit left rotation (`shift` reduced mod 64).
static inline uint64_t HelixSimd_Rotl64(uint64_t x, uint32_t shift) {
    uint32_t s = shift & 63U;
    return (x << s) | (x >> ((64U - s) & 63U));
}

// O(1) cyclic next-set-bit search in a 64-bit occupancy bitmask starting at
// `startBit & 63`: returns the smallest offset `d` in `[0..63]` such that
// bit `(startBit + d) & 63` is 1, or -1 if `mask == 0ULL`. Replaces linear
// 64-bucket wheel scans with 2 hardware instructions (`ror` + `ctz64`).
static inline int HelixSimd_FindNextSetCyclic64(uint64_t mask,
                                                uint32_t startBit) {
    if (mask == 0ULL) {
        return -1;
    }
    return (int)HelixSwar_Ctz64(HelixSimd_Rotr64(mask, startBit));
}

// Build an undefined-shift-safe 64-bit cyclic bitmask covering `steps`
// consecutive buckets starting at `startBit & 63` (wrapping modulo 64).
static inline uint64_t HelixSimd_CyclicRangeMask64(uint32_t startBit,
                                                   uint32_t steps) {
    if (steps == 0U) {
        return 0ULL;
    }
    if (steps >= 64U) {
        return ~0ULL;
    }
    uint64_t baseMask = (1ULL << steps) - 1ULL;
    return HelixSimd_Rotl64(baseMask, startBit);
}

// 8-wide 64-byte SIMD bitwise-difference OR reduction: computes
// `OR_{i=0..n-1} (vals[i] ^ vals[0])` at 64B/iter (NEON / AVX2 / SSE2) so
// byte-skipping 256-radix region sorting skips constant byte slices in O(1).
static inline uint64_t HelixSimd_XorDiffOr64(const uint64_t *vals, size_t n) {
    if (n <= 1U) {
        return 0ULL;
    }
    const uint64_t ref = vals[0];
    size_t i = 1U;
    uint64_t acc = 0ULL;
#if defined(HELIX_SIMD_NEON)
    uint64x2_t refV = vdupq_n_u64(ref);
    uint64x2_t or01 = vdupq_n_u64(0ULL);
    uint64x2_t or23 = vdupq_n_u64(0ULL);
    for (; i + 8U <= n; i += 8U) {
        uint64x2_t d0 = veorq_u64(vld1q_u64(vals + i + 0U), refV);
        uint64x2_t d1 = veorq_u64(vld1q_u64(vals + i + 2U), refV);
        uint64x2_t d2 = veorq_u64(vld1q_u64(vals + i + 4U), refV);
        uint64x2_t d3 = veorq_u64(vld1q_u64(vals + i + 6U), refV);
        or01 = vorrq_u64(or01, vorrq_u64(d0, d1));
        or23 = vorrq_u64(or23, vorrq_u64(d2, d3));
    }
    uint64x2_t merged = vorrq_u64(or01, or23);
    acc = vgetq_lane_u64(merged, 0) | vgetq_lane_u64(merged, 1);
#elif defined(HELIX_SIMD_AVX2)
    __m256i refV = _mm256_set1_epi64x((long long)ref);
    __m256i or0 = _mm256_setzero_si256();
    __m256i or1 = _mm256_setzero_si256();
    for (; i + 8U <= n; i += 8U) {
        __m256i v0 = _mm256_loadu_si256((const __m256i *)(vals + i + 0U));
        __m256i v1 = _mm256_loadu_si256((const __m256i *)(vals + i + 4U));
        or0 = _mm256_or_si256(or0, _mm256_xor_si256(v0, refV));
        or1 = _mm256_or_si256(or1, _mm256_xor_si256(v1, refV));
    }
    __m256i merged = _mm256_or_si256(or0, or1);
    __m128i lo = _mm256_castsi256_si128(merged);
    __m128i hi = _mm256_extracti128_si256(merged, 1);
    __m128i m128 = _mm_or_si128(lo, hi);
    acc = (uint64_t)_mm_cvtsi128_si64(m128) |
          (uint64_t)_mm_cvtsi128_si64(_mm_srli_si128(m128, 8));
#elif defined(HELIX_SIMD_SSE2) && (UINTPTR_MAX == UINT64_MAX)
    __m128i refV = _mm_set1_epi64x((long long)ref);
    __m128i or0 = _mm_setzero_si128();
    __m128i or1 = _mm_setzero_si128();
    for (; i + 8U <= n; i += 8U) {
        __m128i d0 = _mm_xor_si128(
            _mm_loadu_si128((const __m128i *)(vals + i + 0U)), refV);
        __m128i d1 = _mm_xor_si128(
            _mm_loadu_si128((const __m128i *)(vals + i + 2U)), refV);
        __m128i d2 = _mm_xor_si128(
            _mm_loadu_si128((const __m128i *)(vals + i + 4U)), refV);
        __m128i d3 = _mm_xor_si128(
            _mm_loadu_si128((const __m128i *)(vals + i + 6U)), refV);
        or0 = _mm_or_si128(or0, _mm_or_si128(d0, d1));
        or1 = _mm_or_si128(or1, _mm_or_si128(d2, d3));
    }
    __m128i m128 = _mm_or_si128(or0, or1);
    acc = (uint64_t)_mm_cvtsi128_si64(m128) |
          (uint64_t)_mm_cvtsi128_si64(_mm_srli_si128(m128, 8));
#endif
#if defined(__clang__)
    // Scalar tail has strictly < 8 elements; suppress dead auto-vectorized
    // second SIMD loop that doubles code size on ARM64/x86_64.
#pragma clang loop vectorize(disable) unroll(disable)
#endif
    for (; i < n; i++) {
        acc |= (vals[i] ^ ref);
    }
    return acc;
}

// Single-pass 64-byte (full cache-line = 32 KiB heap) SIMD card-table merge
// and selective zero-clear for Finish-Group `helix_workerOldMergeCards`:
//   - Examines `drain[0..63]`, `snap[0..63]`, and optional `deltaSnap[0..63]`
//     (NULL when `oldGroupDeltaBundleSnap` proves `deltaSnap` is clean).
//   - Returns `false` with ZERO memory writes when all examined bytes are 0
//     (preserving clean demand-zero pages with zero write faults).
//   - Otherwise selectively vector-zeroes ONLY tables containing non-zero
//     bytes, writes exact 64-bit bitmasks:
//       *outDrainDirtyMask   : bit k == 1 iff drain[k] == HELIX_CARD_DIRTY (1)
//       *outPreserveYoungMask: bit k == 1 iff (drain[k] | snap[k]) != 0
//     and returns `true`.
static inline bool HelixSimd_MergeCardLine64(uint8_t drain[64],
                                             uint8_t snap[64],
                                             uint8_t *deltaSnapOrNull,
                                             uint64_t *outDrainDirtyMask,
                                             uint64_t *outPreserveYoungMask) {
#if defined(HELIX_SIMD_NEON) &&                                                \
    (!defined(__BYTE_ORDER__) || (__BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__))
    uint8x16_t d0 = vld1q_u8(drain + 0U);
    uint8x16_t d1 = vld1q_u8(drain + 16U);
    uint8x16_t d2 = vld1q_u8(drain + 32U);
    uint8x16_t d3 = vld1q_u8(drain + 48U);
    uint8x16_t dAny = vorrq_u8(vorrq_u8(d0, d1), vorrq_u8(d2, d3));

    uint8x16_t s0 = vld1q_u8(snap + 0U);
    uint8x16_t s1 = vld1q_u8(snap + 16U);
    uint8x16_t s2 = vld1q_u8(snap + 32U);
    uint8x16_t s3 = vld1q_u8(snap + 48U);
    uint8x16_t sAny = vorrq_u8(vorrq_u8(s0, s1), vorrq_u8(s2, s3));
    uint8x16_t allAny = vorrq_u8(dAny, sAny);

    uint8x16_t xAny = vdupq_n_u8(0U);
    if (deltaSnapOrNull != NULL) {
        uint8x16_t x0 = vld1q_u8(deltaSnapOrNull + 0U);
        uint8x16_t x1 = vld1q_u8(deltaSnapOrNull + 16U);
        uint8x16_t x2 = vld1q_u8(deltaSnapOrNull + 32U);
        uint8x16_t x3 = vld1q_u8(deltaSnapOrNull + 48U);
        xAny = vorrq_u8(vorrq_u8(x0, x1), vorrq_u8(x2, x3));
        allAny = vorrq_u8(allAny, xAny);
    }
    if (!helixNeonAnyNonZeroU32(vreinterpretq_u32_u8(allAny))) {
        *outDrainDirtyMask = 0ULL;
        *outPreserveYoungMask = 0ULL;
        return false;
    }
    bool deltaNz = (deltaSnapOrNull != NULL) &&
                   helixNeonAnyNonZeroU32(vreinterpretq_u32_u8(xAny));
    bool drainNz = helixNeonAnyNonZeroU32(vreinterpretq_u32_u8(dAny));
    bool snapNz = helixNeonAnyNonZeroU32(vreinterpretq_u32_u8(sAny));
    uint8x16_t zero = vdupq_n_u8(0U);
    if (deltaNz) {
        vst1q_u8(deltaSnapOrNull + 0U, zero);
        vst1q_u8(deltaSnapOrNull + 16U, zero);
        vst1q_u8(deltaSnapOrNull + 32U, zero);
        vst1q_u8(deltaSnapOrNull + 48U, zero);
    }
    if (drainNz) {
        vst1q_u8(drain + 0U, zero);
        vst1q_u8(drain + 16U, zero);
        vst1q_u8(drain + 32U, zero);
        vst1q_u8(drain + 48U, zero);
    }
    if (snapNz) {
        vst1q_u8(snap + 0U, zero);
        vst1q_u8(snap + 16U, zero);
        vst1q_u8(snap + 32U, zero);
        vst1q_u8(snap + 48U, zero);
    }
    if (!drainNz && !snapNz) {
        *outDrainDirtyMask = 0ULL;
        *outPreserveYoungMask = 0ULL;
        return true;
    }
    static const uint8_t kBitPos[16] = {1U, 2U, 4U, 8U, 16U, 32U, 64U, 128U,
                                        1U, 2U, 4U, 8U, 16U, 32U, 64U, 128U};
    uint8x16_t bp = vld1q_u8(kBitPos);
    if (drainNz) {
        uint8x16_t vOne = vdupq_n_u8(HELIX_CARD_DIRTY);
        uint8x16_t m0 = vceqq_u8(d0, vOne);
        uint8x16_t m1 = vceqq_u8(d1, vOne);
        uint8x16_t m2 = vceqq_u8(d2, vOne);
        uint8x16_t m3 = vceqq_u8(d3, vOne);
        uint8x16_t p01 = helixNeonPaddU8(vandq_u8(m0, bp), vandq_u8(m1, bp));
        uint8x16_t p23 = helixNeonPaddU8(vandq_u8(m2, bp), vandq_u8(m3, bp));
        uint8x16_t q0 = helixNeonPaddU8(p01, p23);
        uint8x16_t r0 = helixNeonPaddU8(q0, q0);
        *outDrainDirtyMask = vgetq_lane_u64(vreinterpretq_u64_u8(r0), 0);
    } else {
        *outDrainDirtyMask = 0ULL;
    }
    uint8x16_t u0 = vorrq_u8(d0, s0);
    uint8x16_t u1 = vorrq_u8(d1, s1);
    uint8x16_t u2 = vorrq_u8(d2, s2);
    uint8x16_t u3 = vorrq_u8(d3, s3);
    uint8x16_t pm0 = vtstq_u8(u0, u0);
    uint8x16_t pm1 = vtstq_u8(u1, u1);
    uint8x16_t pm2 = vtstq_u8(u2, u2);
    uint8x16_t pm3 = vtstq_u8(u3, u3);
    uint8x16_t pp01 = helixNeonPaddU8(vandq_u8(pm0, bp), vandq_u8(pm1, bp));
    uint8x16_t pp23 = helixNeonPaddU8(vandq_u8(pm2, bp), vandq_u8(pm3, bp));
    uint8x16_t pq0 = helixNeonPaddU8(pp01, pp23);
    uint8x16_t pr0 = helixNeonPaddU8(pq0, pq0);
    *outPreserveYoungMask = vgetq_lane_u64(vreinterpretq_u64_u8(pr0), 0);
    return true;
#elif defined(HELIX_SIMD_AVX2)
    __m256i d0 = _mm256_loadu_si256((const __m256i *)(drain + 0U));
    __m256i d1 = _mm256_loadu_si256((const __m256i *)(drain + 32U));
    __m256i dAny = _mm256_or_si256(d0, d1);
    __m256i s0 = _mm256_loadu_si256((const __m256i *)(snap + 0U));
    __m256i s1 = _mm256_loadu_si256((const __m256i *)(snap + 32U));
    __m256i sAny = _mm256_or_si256(s0, s1);
    bool drainNz = (_mm256_testz_si256(dAny, dAny) == 0);
    bool snapNz = (_mm256_testz_si256(sAny, sAny) == 0);
    bool deltaNz = false;
    if (deltaSnapOrNull != NULL) {
        __m256i x0 =
            _mm256_loadu_si256((const __m256i *)(deltaSnapOrNull + 0U));
        __m256i x1 =
            _mm256_loadu_si256((const __m256i *)(deltaSnapOrNull + 32U));
        __m256i xAny = _mm256_or_si256(x0, x1);
        deltaNz = (_mm256_testz_si256(xAny, xAny) == 0);
    }
    if (!drainNz && !snapNz && !deltaNz) {
        *outDrainDirtyMask = 0ULL;
        *outPreserveYoungMask = 0ULL;
        return false;
    }
    __m256i zero = _mm256_setzero_si256();
    if (deltaNz) {
        _mm256_storeu_si256((__m256i *)(deltaSnapOrNull + 0U), zero);
        _mm256_storeu_si256((__m256i *)(deltaSnapOrNull + 32U), zero);
    }
    if (drainNz) {
        _mm256_storeu_si256((__m256i *)(drain + 0U), zero);
        _mm256_storeu_si256((__m256i *)(drain + 32U), zero);
        __m256i vOne = _mm256_set1_epi8((char)HELIX_CARD_DIRTY);
        uint32_t k0 =
            (uint32_t)_mm256_movemask_epi8(_mm256_cmpeq_epi8(d0, vOne));
        uint32_t k1 =
            (uint32_t)_mm256_movemask_epi8(_mm256_cmpeq_epi8(d1, vOne));
        *outDrainDirtyMask = (uint64_t)k0 | ((uint64_t)k1 << 32);
    } else {
        *outDrainDirtyMask = 0ULL;
    }
    if (snapNz) {
        _mm256_storeu_si256((__m256i *)(snap + 0U), zero);
        _mm256_storeu_si256((__m256i *)(snap + 32U), zero);
    }
    if (drainNz || snapNz) {
        __m256i u0 = _mm256_or_si256(d0, s0);
        __m256i u1 = _mm256_or_si256(d1, s1);
        uint32_t p0 =
            ~(uint32_t)_mm256_movemask_epi8(_mm256_cmpeq_epi8(u0, zero));
        uint32_t p1 =
            ~(uint32_t)_mm256_movemask_epi8(_mm256_cmpeq_epi8(u1, zero));
        *outPreserveYoungMask = (uint64_t)p0 | ((uint64_t)p1 << 32);
    } else {
        *outPreserveYoungMask = 0ULL;
    }
    return true;
#elif defined(HELIX_SIMD_SSE2)
    __m128i zero = _mm_setzero_si128();
    __m128i d0 = _mm_loadu_si128((const __m128i *)(drain + 0U));
    __m128i d1 = _mm_loadu_si128((const __m128i *)(drain + 16U));
    __m128i d2 = _mm_loadu_si128((const __m128i *)(drain + 32U));
    __m128i d3 = _mm_loadu_si128((const __m128i *)(drain + 48U));
    __m128i dAny = _mm_or_si128(_mm_or_si128(d0, d1), _mm_or_si128(d2, d3));

    __m128i s0 = _mm_loadu_si128((const __m128i *)(snap + 0U));
    __m128i s1 = _mm_loadu_si128((const __m128i *)(snap + 16U));
    __m128i s2 = _mm_loadu_si128((const __m128i *)(snap + 32U));
    __m128i s3 = _mm_loadu_si128((const __m128i *)(snap + 48U));
    __m128i sAny = _mm_or_si128(_mm_or_si128(s0, s1), _mm_or_si128(s2, s3));

    bool drainNz = (_mm_movemask_epi8(_mm_cmpeq_epi8(dAny, zero)) != 0xFFFF);
    bool snapNz = (_mm_movemask_epi8(_mm_cmpeq_epi8(sAny, zero)) != 0xFFFF);
    bool deltaNz = false;
    if (deltaSnapOrNull != NULL) {
        __m128i x0 = _mm_loadu_si128((const __m128i *)(deltaSnapOrNull + 0U));
        __m128i x1 = _mm_loadu_si128((const __m128i *)(deltaSnapOrNull + 16U));
        __m128i x2 = _mm_loadu_si128((const __m128i *)(deltaSnapOrNull + 32U));
        __m128i x3 = _mm_loadu_si128((const __m128i *)(deltaSnapOrNull + 48U));
        __m128i xAny = _mm_or_si128(_mm_or_si128(x0, x1), _mm_or_si128(x2, x3));
        deltaNz = (_mm_movemask_epi8(_mm_cmpeq_epi8(xAny, zero)) != 0xFFFF);
    }
    if (!drainNz && !snapNz && !deltaNz) {
        *outDrainDirtyMask = 0ULL;
        *outPreserveYoungMask = 0ULL;
        return false;
    }
    if (deltaNz) {
        _mm_storeu_si128((__m128i *)(deltaSnapOrNull + 0U), zero);
        _mm_storeu_si128((__m128i *)(deltaSnapOrNull + 16U), zero);
        _mm_storeu_si128((__m128i *)(deltaSnapOrNull + 32U), zero);
        _mm_storeu_si128((__m128i *)(deltaSnapOrNull + 48U), zero);
    }
    if (drainNz) {
        _mm_storeu_si128((__m128i *)(drain + 0U), zero);
        _mm_storeu_si128((__m128i *)(drain + 16U), zero);
        _mm_storeu_si128((__m128i *)(drain + 32U), zero);
        _mm_storeu_si128((__m128i *)(drain + 48U), zero);
        __m128i vOne = _mm_set1_epi8((char)HELIX_CARD_DIRTY);
        uint64_t k0 =
            (uint64_t)((uint32_t)_mm_movemask_epi8(_mm_cmpeq_epi8(d0, vOne)) &
                       0xFFFFU);
        uint64_t k1 =
            (uint64_t)((uint32_t)_mm_movemask_epi8(_mm_cmpeq_epi8(d1, vOne)) &
                       0xFFFFU);
        uint64_t k2 =
            (uint64_t)((uint32_t)_mm_movemask_epi8(_mm_cmpeq_epi8(d2, vOne)) &
                       0xFFFFU);
        uint64_t k3 =
            (uint64_t)((uint32_t)_mm_movemask_epi8(_mm_cmpeq_epi8(d3, vOne)) &
                       0xFFFFU);
        *outDrainDirtyMask = k0 | (k1 << 16) | (k2 << 32) | (k3 << 48);
    } else {
        *outDrainDirtyMask = 0ULL;
    }
    if (snapNz) {
        _mm_storeu_si128((__m128i *)(snap + 0U), zero);
        _mm_storeu_si128((__m128i *)(snap + 16U), zero);
        _mm_storeu_si128((__m128i *)(snap + 32U), zero);
        _mm_storeu_si128((__m128i *)(snap + 48U), zero);
    }
    if (drainNz || snapNz) {
        uint64_t p0 = (uint64_t)((~(uint32_t)_mm_movemask_epi8(_mm_cmpeq_epi8(
                                     _mm_or_si128(d0, s0), zero))) &
                                 0xFFFFU);
        uint64_t p1 = (uint64_t)((~(uint32_t)_mm_movemask_epi8(_mm_cmpeq_epi8(
                                     _mm_or_si128(d1, s1), zero))) &
                                 0xFFFFU);
        uint64_t p2 = (uint64_t)((~(uint32_t)_mm_movemask_epi8(_mm_cmpeq_epi8(
                                     _mm_or_si128(d2, s2), zero))) &
                                 0xFFFFU);
        uint64_t p3 = (uint64_t)((~(uint32_t)_mm_movemask_epi8(_mm_cmpeq_epi8(
                                     _mm_or_si128(d3, s3), zero))) &
                                 0xFFFFU);
        *outPreserveYoungMask = p0 | (p1 << 16) | (p2 << 32) | (p3 << 48);
    } else {
        *outPreserveYoungMask = 0ULL;
    }
    return true;
#else
    uint64_t d0 = HelixSwar_LoadLE64(drain + 0U);
    uint64_t d1 = HelixSwar_LoadLE64(drain + 8U);
    uint64_t d2 = HelixSwar_LoadLE64(drain + 16U);
    uint64_t d3 = HelixSwar_LoadLE64(drain + 24U);
    uint64_t d4 = HelixSwar_LoadLE64(drain + 32U);
    uint64_t d5 = HelixSwar_LoadLE64(drain + 40U);
    uint64_t d6 = HelixSwar_LoadLE64(drain + 48U);
    uint64_t d7 = HelixSwar_LoadLE64(drain + 56U);
    uint64_t dOr = (d0 | d1) | (d2 | d3) | (d4 | d5) | (d6 | d7);

    uint64_t s0 = HelixSwar_LoadLE64(snap + 0U);
    uint64_t s1 = HelixSwar_LoadLE64(snap + 8U);
    uint64_t s2 = HelixSwar_LoadLE64(snap + 16U);
    uint64_t s3 = HelixSwar_LoadLE64(snap + 24U);
    uint64_t s4 = HelixSwar_LoadLE64(snap + 32U);
    uint64_t s5 = HelixSwar_LoadLE64(snap + 40U);
    uint64_t s6 = HelixSwar_LoadLE64(snap + 48U);
    uint64_t s7 = HelixSwar_LoadLE64(snap + 56U);
    uint64_t sOr = (s0 | s1) | (s2 | s3) | (s4 | s5) | (s6 | s7);

    bool deltaNz = false;
    if (deltaSnapOrNull != NULL) {
        uint64_t x0 = HelixSwar_LoadLE64(deltaSnapOrNull + 0U);
        uint64_t x1 = HelixSwar_LoadLE64(deltaSnapOrNull + 8U);
        uint64_t x2 = HelixSwar_LoadLE64(deltaSnapOrNull + 16U);
        uint64_t x3 = HelixSwar_LoadLE64(deltaSnapOrNull + 24U);
        uint64_t x4 = HelixSwar_LoadLE64(deltaSnapOrNull + 32U);
        uint64_t x5 = HelixSwar_LoadLE64(deltaSnapOrNull + 40U);
        uint64_t x6 = HelixSwar_LoadLE64(deltaSnapOrNull + 48U);
        uint64_t x7 = HelixSwar_LoadLE64(deltaSnapOrNull + 56U);
        if (((x0 | x1) | (x2 | x3) | (x4 | x5) | (x6 | x7)) != 0ULL) {
            deltaNz = true;
            if (x0 != 0ULL)
                HelixSwar_StoreLE64(deltaSnapOrNull + 0U, 0ULL);
            if (x1 != 0ULL)
                HelixSwar_StoreLE64(deltaSnapOrNull + 8U, 0ULL);
            if (x2 != 0ULL)
                HelixSwar_StoreLE64(deltaSnapOrNull + 16U, 0ULL);
            if (x3 != 0ULL)
                HelixSwar_StoreLE64(deltaSnapOrNull + 24U, 0ULL);
            if (x4 != 0ULL)
                HelixSwar_StoreLE64(deltaSnapOrNull + 32U, 0ULL);
            if (x5 != 0ULL)
                HelixSwar_StoreLE64(deltaSnapOrNull + 40U, 0ULL);
            if (x6 != 0ULL)
                HelixSwar_StoreLE64(deltaSnapOrNull + 48U, 0ULL);
            if (x7 != 0ULL)
                HelixSwar_StoreLE64(deltaSnapOrNull + 56U, 0ULL);
        }
    }
    if ((dOr | sOr) == 0ULL && !deltaNz) {
        *outDrainDirtyMask = 0ULL;
        *outPreserveYoungMask = 0ULL;
        return false;
    }
    if (dOr != 0ULL) {
        if (d0 != 0ULL)
            HelixSwar_StoreLE64(drain + 0U, 0ULL);
        if (d1 != 0ULL)
            HelixSwar_StoreLE64(drain + 8U, 0ULL);
        if (d2 != 0ULL)
            HelixSwar_StoreLE64(drain + 16U, 0ULL);
        if (d3 != 0ULL)
            HelixSwar_StoreLE64(drain + 24U, 0ULL);
        if (d4 != 0ULL)
            HelixSwar_StoreLE64(drain + 32U, 0ULL);
        if (d5 != 0ULL)
            HelixSwar_StoreLE64(drain + 40U, 0ULL);
        if (d6 != 0ULL)
            HelixSwar_StoreLE64(drain + 48U, 0ULL);
        if (d7 != 0ULL)
            HelixSwar_StoreLE64(drain + 56U, 0ULL);
        *outDrainDirtyMask = ((uint64_t)HelixSwar_ByteEq1Mask64(d0)) |
                             ((uint64_t)HelixSwar_ByteEq1Mask64(d1) << 8U) |
                             ((uint64_t)HelixSwar_ByteEq1Mask64(d2) << 16U) |
                             ((uint64_t)HelixSwar_ByteEq1Mask64(d3) << 24U) |
                             ((uint64_t)HelixSwar_ByteEq1Mask64(d4) << 32U) |
                             ((uint64_t)HelixSwar_ByteEq1Mask64(d5) << 40U) |
                             ((uint64_t)HelixSwar_ByteEq1Mask64(d6) << 48U) |
                             ((uint64_t)HelixSwar_ByteEq1Mask64(d7) << 56U);
    } else {
        *outDrainDirtyMask = 0ULL;
    }
    if (sOr != 0ULL) {
        if (s0 != 0ULL)
            HelixSwar_StoreLE64(snap + 0U, 0ULL);
        if (s1 != 0ULL)
            HelixSwar_StoreLE64(snap + 8U, 0ULL);
        if (s2 != 0ULL)
            HelixSwar_StoreLE64(snap + 16U, 0ULL);
        if (s3 != 0ULL)
            HelixSwar_StoreLE64(snap + 24U, 0ULL);
        if (s4 != 0ULL)
            HelixSwar_StoreLE64(snap + 32U, 0ULL);
        if (s5 != 0ULL)
            HelixSwar_StoreLE64(snap + 40U, 0ULL);
        if (s6 != 0ULL)
            HelixSwar_StoreLE64(snap + 48U, 0ULL);
        if (s7 != 0ULL)
            HelixSwar_StoreLE64(snap + 56U, 0ULL);
    }
    if ((dOr | sOr) != 0ULL) {
        *outPreserveYoungMask =
            ((uint64_t)HelixSwar_ByteNonZeroMask64(d0 | s0)) |
            ((uint64_t)HelixSwar_ByteNonZeroMask64(d1 | s1) << 8U) |
            ((uint64_t)HelixSwar_ByteNonZeroMask64(d2 | s2) << 16U) |
            ((uint64_t)HelixSwar_ByteNonZeroMask64(d3 | s3) << 24U) |
            ((uint64_t)HelixSwar_ByteNonZeroMask64(d4 | s4) << 32U) |
            ((uint64_t)HelixSwar_ByteNonZeroMask64(d5 | s5) << 40U) |
            ((uint64_t)HelixSwar_ByteNonZeroMask64(d6 | s6) << 48U) |
            ((uint64_t)HelixSwar_ByteNonZeroMask64(d7 | s7) << 56U);
    } else {
        *outPreserveYoungMask = 0ULL;
    }
    return true;
#endif
}

// Single-pass 64-byte SIMD `cardSnapshot` clear + `HELIX_CARD_DIRTY` (1)
// bitmask extraction for `helix_workerYoungEvac` (CSet clear & dense low-
// survival run clear when `oldActive == true`). Skips clean lines with ZERO
// writes (0 demand-zero page faults).
static inline bool
HelixSimd_ClearSnapAndExtractDirty64(uint8_t snap[64],
                                     uint64_t *outDirtyEq1Mask) {
#if defined(HELIX_SIMD_NEON) &&                                                \
    (!defined(__BYTE_ORDER__) || (__BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__))
    uint8x16_t s0 = vld1q_u8(snap + 0U);
    uint8x16_t s1 = vld1q_u8(snap + 16U);
    uint8x16_t s2 = vld1q_u8(snap + 32U);
    uint8x16_t s3 = vld1q_u8(snap + 48U);
    uint8x16_t any = vorrq_u8(vorrq_u8(s0, s1), vorrq_u8(s2, s3));
    if (!helixNeonAnyNonZeroU32(vreinterpretq_u32_u8(any))) {
        *outDirtyEq1Mask = 0ULL;
        return false;
    }
    uint8x16_t zero = vdupq_n_u8(0U);
    vst1q_u8(snap + 0U, zero);
    vst1q_u8(snap + 16U, zero);
    vst1q_u8(snap + 32U, zero);
    vst1q_u8(snap + 48U, zero);
    uint8x16_t vOne = vdupq_n_u8(HELIX_CARD_DIRTY);
    uint8x16_t m0 = vceqq_u8(s0, vOne);
    uint8x16_t m1 = vceqq_u8(s1, vOne);
    uint8x16_t m2 = vceqq_u8(s2, vOne);
    uint8x16_t m3 = vceqq_u8(s3, vOne);
    static const uint8_t kBitPos[16] = {1U, 2U, 4U, 8U, 16U, 32U, 64U, 128U,
                                        1U, 2U, 4U, 8U, 16U, 32U, 64U, 128U};
    uint8x16_t bp = vld1q_u8(kBitPos);
    uint8x16_t p01 = helixNeonPaddU8(vandq_u8(m0, bp), vandq_u8(m1, bp));
    uint8x16_t p23 = helixNeonPaddU8(vandq_u8(m2, bp), vandq_u8(m3, bp));
    uint8x16_t q0 = helixNeonPaddU8(p01, p23);
    uint8x16_t r0 = helixNeonPaddU8(q0, q0);
    *outDirtyEq1Mask = vgetq_lane_u64(vreinterpretq_u64_u8(r0), 0);
    return true;
#elif defined(HELIX_SIMD_AVX2)
    __m256i s0 = _mm256_loadu_si256((const __m256i *)(snap + 0U));
    __m256i s1 = _mm256_loadu_si256((const __m256i *)(snap + 32U));
    __m256i any = _mm256_or_si256(s0, s1);
    if (_mm256_testz_si256(any, any) != 0) {
        *outDirtyEq1Mask = 0ULL;
        return false;
    }
    __m256i zero = _mm256_setzero_si256();
    _mm256_storeu_si256((__m256i *)(snap + 0U), zero);
    _mm256_storeu_si256((__m256i *)(snap + 32U), zero);
    __m256i vOne = _mm256_set1_epi8((char)HELIX_CARD_DIRTY);
    uint32_t k0 = (uint32_t)_mm256_movemask_epi8(_mm256_cmpeq_epi8(s0, vOne));
    uint32_t k1 = (uint32_t)_mm256_movemask_epi8(_mm256_cmpeq_epi8(s1, vOne));
    *outDirtyEq1Mask = (uint64_t)k0 | ((uint64_t)k1 << 32);
    return true;
#elif defined(HELIX_SIMD_SSE2)
    __m128i zero = _mm_setzero_si128();
    __m128i s0 = _mm_loadu_si128((const __m128i *)(snap + 0U));
    __m128i s1 = _mm_loadu_si128((const __m128i *)(snap + 16U));
    __m128i s2 = _mm_loadu_si128((const __m128i *)(snap + 32U));
    __m128i s3 = _mm_loadu_si128((const __m128i *)(snap + 48U));
    __m128i any = _mm_or_si128(_mm_or_si128(s0, s1), _mm_or_si128(s2, s3));
    if (_mm_movemask_epi8(_mm_cmpeq_epi8(any, zero)) == 0xFFFF) {
        *outDirtyEq1Mask = 0ULL;
        return false;
    }
    _mm_storeu_si128((__m128i *)(snap + 0U), zero);
    _mm_storeu_si128((__m128i *)(snap + 16U), zero);
    _mm_storeu_si128((__m128i *)(snap + 32U), zero);
    _mm_storeu_si128((__m128i *)(snap + 48U), zero);
    __m128i vOne = _mm_set1_epi8((char)HELIX_CARD_DIRTY);
    uint64_t k0 =
        (uint64_t)((uint32_t)_mm_movemask_epi8(_mm_cmpeq_epi8(s0, vOne)) &
                   0xFFFFU);
    uint64_t k1 =
        (uint64_t)((uint32_t)_mm_movemask_epi8(_mm_cmpeq_epi8(s1, vOne)) &
                   0xFFFFU);
    uint64_t k2 =
        (uint64_t)((uint32_t)_mm_movemask_epi8(_mm_cmpeq_epi8(s2, vOne)) &
                   0xFFFFU);
    uint64_t k3 =
        (uint64_t)((uint32_t)_mm_movemask_epi8(_mm_cmpeq_epi8(s3, vOne)) &
                   0xFFFFU);
    *outDirtyEq1Mask = k0 | (k1 << 16) | (k2 << 32) | (k3 << 48);
    return true;
#else
    uint64_t s0 = HelixSwar_LoadLE64(snap + 0U);
    uint64_t s1 = HelixSwar_LoadLE64(snap + 8U);
    uint64_t s2 = HelixSwar_LoadLE64(snap + 16U);
    uint64_t s3 = HelixSwar_LoadLE64(snap + 24U);
    uint64_t s4 = HelixSwar_LoadLE64(snap + 32U);
    uint64_t s5 = HelixSwar_LoadLE64(snap + 40U);
    uint64_t s6 = HelixSwar_LoadLE64(snap + 48U);
    uint64_t s7 = HelixSwar_LoadLE64(snap + 56U);
    if (((s0 | s1) | (s2 | s3) | (s4 | s5) | (s6 | s7)) == 0ULL) {
        *outDirtyEq1Mask = 0ULL;
        return false;
    }
    if (s0 != 0ULL)
        HelixSwar_StoreLE64(snap + 0U, 0ULL);
    if (s1 != 0ULL)
        HelixSwar_StoreLE64(snap + 8U, 0ULL);
    if (s2 != 0ULL)
        HelixSwar_StoreLE64(snap + 16U, 0ULL);
    if (s3 != 0ULL)
        HelixSwar_StoreLE64(snap + 24U, 0ULL);
    if (s4 != 0ULL)
        HelixSwar_StoreLE64(snap + 32U, 0ULL);
    if (s5 != 0ULL)
        HelixSwar_StoreLE64(snap + 40U, 0ULL);
    if (s6 != 0ULL)
        HelixSwar_StoreLE64(snap + 48U, 0ULL);
    if (s7 != 0ULL)
        HelixSwar_StoreLE64(snap + 56U, 0ULL);
    *outDirtyEq1Mask = ((uint64_t)HelixSwar_ByteEq1Mask64(s0)) |
                       ((uint64_t)HelixSwar_ByteEq1Mask64(s1) << 8U) |
                       ((uint64_t)HelixSwar_ByteEq1Mask64(s2) << 16U) |
                       ((uint64_t)HelixSwar_ByteEq1Mask64(s3) << 24U) |
                       ((uint64_t)HelixSwar_ByteEq1Mask64(s4) << 32U) |
                       ((uint64_t)HelixSwar_ByteEq1Mask64(s5) << 40U) |
                       ((uint64_t)HelixSwar_ByteEq1Mask64(s6) << 48U) |
                       ((uint64_t)HelixSwar_ByteEq1Mask64(s7) << 56U);
    return true;
#endif
}

// Cache-friendly SIMD streaming zeroer for background idle warm-region
// pre-zeroing: bypasses L1/L2/L3 caches via non-temporal vector stores on
// x86_64 (`vmovntdq`/`movntdq` + `sfence`) and ARM64 NEON (`stnp q, q` +
// release fence) so idle pre-zeroing never evicts hot mutator working sets
// and never collapses into cache-allocating `bzero`/`memset`. Falls back
// cleanly to memset under ASan/TSan/MSan/UBSan/CBMC/32-bit/unaligned.
static inline void HelixSimd_StreamZero64B(void *dst, size_t len) {
    if (len == 0U) {
        return;
    }
#if !defined(HELIX_SIMD_NO_STREAM_STORE) && defined(HELIX_SIMD_AVX2)
    if ((((uintptr_t)dst & 63U) == 0U) && ((len & 63U) == 0U)) {
        uint8_t *p = (uint8_t *)dst;
        const __m256i z = _mm256_setzero_si256();
        for (size_t off = 0U; off < len; off += 64U) {
            _mm256_stream_si256((__m256i *)(p + off + 0U), z);
            _mm256_stream_si256((__m256i *)(p + off + 32U), z);
        }
        _mm_sfence();
        return;
    }
#elif !defined(HELIX_SIMD_NO_STREAM_STORE) && defined(HELIX_SIMD_SSE2)
    if ((((uintptr_t)dst & 63U) == 0U) && ((len & 63U) == 0U)) {
        uint8_t *p = (uint8_t *)dst;
        const __m128i z = _mm_setzero_si128();
        for (size_t off = 0U; off < len; off += 64U) {
            _mm_stream_si128((__m128i *)(p + off + 0U), z);
            _mm_stream_si128((__m128i *)(p + off + 16U), z);
            _mm_stream_si128((__m128i *)(p + off + 32U), z);
            _mm_stream_si128((__m128i *)(p + off + 48U), z);
        }
        _mm_sfence();
        return;
    }
#elif !defined(HELIX_SIMD_NO_STREAM_STORE) && defined(HELIX_SIMD_NEON)
    if ((((uintptr_t)dst & 63U) == 0U) && ((len & 63U) == 0U)) {
        uint8_t *p = (uint8_t *)dst;
#if defined(HELIX_SIMD_NEON_AARCH64) && defined(HELIX_SIMD_HAS_NT_STORE)
        typedef uint64_t helix_nt_u64x4
            __attribute__((vector_size(32), aligned(16), __may_alias__));
        const helix_nt_u64x4 z = {0ULL, 0ULL, 0ULL, 0ULL};
        for (size_t off = 0U; off < len; off += 64U) {
            __builtin_nontemporal_store(
                z, (helix_nt_u64x4 *)(void *)(p + off + 0U));
            __builtin_nontemporal_store(
                z, (helix_nt_u64x4 *)(void *)(p + off + 32U));
        }
        atomic_thread_fence(memory_order_release);
#elif defined(HELIX_SIMD_NEON_AARCH64) && defined(__GNUC__)
        const uint8x16_t z = vdupq_n_u8(0U);
        for (size_t off = 0U; off < len; off += 64U) {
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
        for (size_t off = 0U; off < len; off += 64U) {
            vst1q_u8(p + off + 0U, z);
            vst1q_u8(p + off + 16U, z);
            vst1q_u8(p + off + 32U, z);
            vst1q_u8(p + off + 48U, z);
        }
#endif
        return;
    }
#endif
    HELIX_SIMD_MEMSET(dst, 0, len);
}

// Read-before-write 64-byte SIMD/SWAR cache-line zeroer for sparse GC metadata
// (`CRDT`, `liveBitmap`, `scannedBitmap`, `groupRSets`, `spanQueueState`, and
// auxiliary card tables): returns `false` with ZERO stores when all 64 bytes
// are already 0 (eliminating minor demand-zero page faults, MESI RFO cache-line
// invalidations, and DRAM write-backs on clean lines), or zeroes the line and
// returns `true` when dirty.
static inline bool HelixSimd_ClearIfDirty64B(void *line64) {
    uint8_t *p = (uint8_t *)line64;
#if defined(HELIX_SIMD_NEON)
    uint8x16_t v0 = vld1q_u8(p + 0U);
    uint8x16_t v1 = vld1q_u8(p + 16U);
    uint8x16_t v2 = vld1q_u8(p + 32U);
    uint8x16_t v3 = vld1q_u8(p + 48U);
    uint8x16_t any = vorrq_u8(vorrq_u8(v0, v1), vorrq_u8(v2, v3));
    if (!helixNeonAnyNonZeroU32(vreinterpretq_u32_u8(any))) {
        return false;
    }
    uint8x16_t z = vdupq_n_u8(0U);
    vst1q_u8(p + 0U, z);
    vst1q_u8(p + 16U, z);
    vst1q_u8(p + 32U, z);
    vst1q_u8(p + 48U, z);
    return true;
#elif defined(HELIX_SIMD_AVX2)
    __m256i v0 = helixSimdLoadu256(p + 0U);
    __m256i v1 = helixSimdLoadu256(p + 32U);
    __m256i any = _mm256_or_si256(v0, v1);
    if (_mm256_testz_si256(any, any) != 0) {
        return false;
    }
    __m256i z = _mm256_setzero_si256();
    helixSimdStoreu256(p + 0U, z);
    helixSimdStoreu256(p + 32U, z);
    return true;
#elif defined(HELIX_SIMD_SSE2)
    __m128i z = _mm_setzero_si128();
    __m128i v0 = helixSimdLoadu128(p + 0U);
    __m128i v1 = helixSimdLoadu128(p + 16U);
    __m128i v2 = helixSimdLoadu128(p + 32U);
    __m128i v3 = helixSimdLoadu128(p + 48U);
    __m128i any = _mm_or_si128(_mm_or_si128(v0, v1), _mm_or_si128(v2, v3));
    if (_mm_movemask_epi8(_mm_cmpeq_epi8(any, z)) == 0xFFFF) {
        return false;
    }
    helixSimdStoreu128(p + 0U, z);
    helixSimdStoreu128(p + 16U, z);
    helixSimdStoreu128(p + 32U, z);
    helixSimdStoreu128(p + 48U, z);
    return true;
#else
    uint64_t w0 = HelixSwar_LoadLE64(p + 0U);
    uint64_t w1 = HelixSwar_LoadLE64(p + 8U);
    uint64_t w2 = HelixSwar_LoadLE64(p + 16U);
    uint64_t w3 = HelixSwar_LoadLE64(p + 24U);
    uint64_t w4 = HelixSwar_LoadLE64(p + 32U);
    uint64_t w5 = HelixSwar_LoadLE64(p + 40U);
    uint64_t w6 = HelixSwar_LoadLE64(p + 48U);
    uint64_t w7 = HelixSwar_LoadLE64(p + 56U);
    if (((w0 | w1) | (w2 | w3) | (w4 | w5) | (w6 | w7)) == 0ULL) {
        return false;
    }
    if (w0 != 0ULL)
        HelixSwar_StoreLE64(p + 0U, 0ULL);
    if (w1 != 0ULL)
        HelixSwar_StoreLE64(p + 8U, 0ULL);
    if (w2 != 0ULL)
        HelixSwar_StoreLE64(p + 16U, 0ULL);
    if (w3 != 0ULL)
        HelixSwar_StoreLE64(p + 24U, 0ULL);
    if (w4 != 0ULL)
        HelixSwar_StoreLE64(p + 32U, 0ULL);
    if (w5 != 0ULL)
        HelixSwar_StoreLE64(p + 40U, 0ULL);
    if (w6 != 0ULL)
        HelixSwar_StoreLE64(p + 48U, 0ULL);
    if (w7 != 0ULL)
        HelixSwar_StoreLE64(p + 56U, 0ULL);
    return true;
#endif
}

// Arbitrary-alignment, arbitrary-length read-before-write zeroer: peels any
// unaligned head to a 64B cache-line boundary on multi-line spans, sweeps
// interior 64B cache lines via `HelixSimd_ClearIfDirty64B`, and finishes 8B
// SWAR words + sub-word byte tails without touching already-zero memory.
static inline void HelixSimd_ClearIfDirtyRange(void *dst, size_t byteLen) {
    if (dst == NULL || byteLen == 0U) {
        return;
    }
    uint8_t *p = (uint8_t *)dst;
    size_t off = 0U;
#if !defined(__CPROVER__)
    if (byteLen >= 128U) {
        size_t mis = (uintptr_t)p & 63U;
        if (mis != 0U) {
            size_t peel = 64U - mis;
#if defined(__clang__)
            // Keep rare unaligned peel/tail loops compact so inlined call sites
            // do not unroll into hundreds of cold basic blocks.
#pragma clang loop vectorize(disable) unroll(disable)
#endif
            while (off + 8U <= peel) {
                if (HelixSwar_LoadLE64(p + off) != 0ULL) {
                    HelixSwar_StoreLE64(p + off, 0ULL);
                }
                off += 8U;
            }
#if defined(__clang__)
#pragma clang loop vectorize(disable) unroll(disable)
#endif
            while (off < peel) {
                if (p[off] != 0U) {
                    p[off] = 0U;
                }
                off++;
            }
        }
    }
#endif
    while (off + 64U <= byteLen) {
        (void)HelixSimd_ClearIfDirty64B(p + off);
        off += 64U;
    }
#if defined(__clang__)
#pragma clang loop vectorize(disable) unroll(disable)
#endif
    while (off + 8U <= byteLen) {
        if (HelixSwar_LoadLE64(p + off) != 0ULL) {
            HelixSwar_StoreLE64(p + off, 0ULL);
        }
        off += 8U;
    }
#if defined(__clang__)
#pragma clang loop vectorize(disable) unroll(disable)
#endif
    while (off < byteLen) {
        if (p[off] != 0U) {
            p[off] = 0U;
        }
        off++;
    }
}

#endif // HELIX_SIMD_H

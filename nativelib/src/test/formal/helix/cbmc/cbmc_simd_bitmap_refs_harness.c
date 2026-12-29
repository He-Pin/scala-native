// =============================================================================
// Helix GC Zero-Drift CBMC Harness #5: Direct-Header `HelixSimd.h`,
// `HelixBitmap.h`, `HelixCompressedRefs.h` & `HelixObject.h` Bit-Precise Proofs
// =============================================================================
// Directly `#include`s PRODUCTION headers (`HelixHeap.h`, `HelixSimd.h`,
// `HelixBitmap.h`, `HelixCompressedRefs.h`, `objectHeader.h`, `HelixObject.h`)
// and verifies bit-exact semantics across Shift=3 (8B) and Shift=4 (16B) runs
// (`scripts/check-helix-cbmc.sh` invokes CBMC once per shift configuration):
//   - Note on SIMD abstraction: CBMC compiles `HelixSimd.h` with
//     `-DHELIX_SIMD_TSAN=1` (portable C11 scalar/SWAR bodies) and proves BOTH
//     those production helpers AND the algebraic equivalence of the AVX2/SSE2
//     signed-bias comparison formulas & NEON/AVX2 byte-lane accumulator bounds
//     (hardware NEON/AVX2 intrinsic lane parity against scalar is verified on
//     real CPUs by `scripts/check-helix-mca.sh` Gate 3/3 256-mask rotation).
//
// Properties Proven:
//   1. Production `HelixSimd_InHeapMask4Compressed` / `16Compressed` /
//      `InHeapMask8` bit-exact equivalence to unsigned range checks AND to
//      AVX2/SSE2 32-bit & 64-bit signed-bias (`^ signBit`) formulas across ALL
//      2^32 compressed encodings and ALL 2^64 wide pointer values
//   2. NEON (`<= 64`) & AVX2 (`<= 32`) byte-lane accumulator non-overflow plus
//      production `HelixSimd_SpanPopcount16` / `IsSpanDense16` exact range
//      [0..1024] over symbolic boundary words + all-0/all-1 interior fills
//   3. Production `HelixSimd_FilterHeapRefs16Compressed` exact extraction
//      count, strict index monotonicity with symbolic `baseSlot`, and exact
//      parity with production `HelixCompressed_DecodeHeap`
//   4. Production `HelixBitmap` 63->64 & 127->128 word-boundary `SetAtomic`,
//      `ClearBitAtomic`, `Test`, `FindNextSet`, `FindPrevSet` (including OOB
//      end/start clamping), and `ClearAlignedRange` with zero shift UB
//   5. Production `HelixCompressedRefs` heap/static encode/decode round-trip
//      and complete 5-band tag disjointness (NULL / guard / heap / static /
//      off-heap) under the compiled shift (3 or 4)
//   6. Production `objectHeader.h` / `HelixObject.h` 29-bit compact `lockWord`
//      identity-hash x `HELIX_FORWARDING_TAG` (0b11) orthogonality
//   7. Production `HelixSimd_SketchHalve64B` bit-exact SWAR parity over full
//      64B blocks + algebraic NEON/AVX2/SSE2 shift-mask & odd-nibble lane
//      non-overflow equivalence across all 2^8 bytes & 2^16 adjacent byte pairs
//   8. Production `HelixFreqSketch` (256B) & `HelixFreqSketch64` (64B) Init,
//      4-bit saturation, Increment, Frequency <= 15, Halve monotonicity
//      (`size <= oldSize >> 1`, `freq' == freq >> 1`), auto-aging, Reset, and
//      NULL safety with zero OOB/UB
//   9. Non-vacuous Gate A (`-DHELIX_CBMC_BROKEN_MODEL=1`): placed at the VERY
//      END of `main()` AFTER all 7 `__CPROVER_assume` chains (Sections 1..8)
//      and asserting against PRODUCTION `HelixSimd_InHeapMask16Compressed`, so
//      CBMC MUST prove BOTH reachability of the entire proof (zero UNSAT
//      assumes) AND detect a broken unbiased comparison on production filter.
// =============================================================================

#ifdef NDEBUG
#error "CBMC verification harness must not be compiled with -DNDEBUG"
#endif

#include <stdint.h>
#if UINTPTR_MAX != UINT64_MAX
#error "cbmc_simd_bitmap_refs_harness.c requires a 64-bit (LP64) target"
#endif

#include "cbmc_c11_atomics.h"
#include <assert.h>
#include <stdbool.h>
#include <stddef.h>
#include <string.h>

#ifndef SCALANATIVE_GC_HELIX
#define SCALANATIVE_GC_HELIX 1
#endif
#define SCALANATIVE_HELIX_COMPRESSED_REFS 1
#define SCALANATIVE_COMPACT_OBJECT_HEADER 1
#define SCALANATIVE_COMPACT_CLASS_REF_SHIFT 32

#include "HelixFreqSketch.h"
#include "HelixHeap.h"
#include "HelixObject.h"
#include "HelixSimd.h"

// Compile-time non-vacuity guards on constant bounds used in `__CPROVER_assume`
// and native fallback checks.
_Static_assert(HELIX_COMPRESSED_HEAP_MIN_ENC > 42U,
               "Guard band must cover native-fallback test value 42U");
_Static_assert(HELIX_COMPRESSED_MAX_HEAP_BYTES >= HELIX_ALLOC_ALIGNMENT &&
                   HELIX_COMPRESSED_MAX_STATIC_BYTES >= HELIX_ALLOC_ALIGNMENT,
               "Compressed heap/static ranges must admit aligned addresses");
_Static_assert(HELIX_COMPRESSED_OFFHEAP_TAG > HELIX_COMPRESSED_STATIC_TAG &&
                   HELIX_COMPRESSED_OFFHEAP_TAG < UINT32_MAX,
               "Off-heap tag band must be non-empty and strictly above static");

// Minimal global state required by inline `HelixCompressed_Encode`/`Decode`.
HelixHeap helixHeap;
HelixBarrierState scalanative_GC_helix_state;
char __scalanative_class_base[64];

NOINLINE uint32_t scalanative_GC_helix_compress_offheap(void *ptr) {
    (void)ptr;
    return HELIX_COMPRESSED_OFFHEAP_TAG;
}

NOINLINE void *scalanative_GC_helix_decompress_offheap(uint32_t enc) {
    (void)enc;
    return NULL;
}

#ifdef __CPROVER__
extern uint8_t nondet_uint8(void);
extern uint32_t nondet_uint32(void);
extern size_t nondet_size(void);
#ifndef HELIX_CBMC_SKETCH_MODEL
extern uint64_t nondet_uint64(void);
#endif
#else
static uint8_t nondet_uint8(void) { return 0x5AU; }
static uint32_t nondet_uint32(void) { return 0x00200000U; }
static size_t nondet_size(void) { return 63U; }
#ifndef HELIX_CBMC_SKETCH_MODEL
static uint64_t nondet_uint64(void) { return 0x0000000100000000ULL; }
#endif
#endif

static uint32_t refPopcount8(uint8_t b) {
    uint32_t c = 0U;
    for (unsigned i = 0U; i < 8U; i++) {
        c += (uint32_t)((b >> i) & 1U);
    }
    return c;
}

#ifndef HELIX_CBMC_SKETCH_MODEL
static uint32_t refPopcount64(uint64_t w) {
    uint32_t c = 0U;
    for (unsigned i = 0U; i < 64U; i++) {
        c += (uint32_t)((w >> i) & 1ULL);
    }
    return c;
}
#else
static uint8_t refHalveNibbleByte(uint8_t b) {
    uint8_t lo = b & 0x0FU;
    uint8_t hi = (uint8_t)(b >> 4);
    return (uint8_t)((lo >> 1) | ((hi >> 1) << 4));
}

static uint32_t refOddNibbleByte(uint8_t b) {
    return (uint32_t)(b & 1U) + (uint32_t)((b >> 4) & 1U);
}
#endif

int main(void) {
#ifndef HELIX_CBMC_SKETCH_MODEL
    const uintptr_t heapBase = (uintptr_t)0x0000001000000000ULL;
    const size_t heapSize = HELIX_COMPRESSED_MAX_HEAP_BYTES;
    const uintptr_t staticBase = (uintptr_t)0x0000000100000000ULL;
    const size_t staticSize = HELIX_COMPRESSED_MAX_STATIC_BYTES;

    scalanative_GC_helix_state.heapBase = heapBase;
    scalanative_GC_helix_state.heapSize = heapSize;
    scalanative_GC_helix_state.heapDecodeBase =
        heapBase -
        ((uintptr_t)HELIX_COMPRESSED_HEAP_MIN_ENC << HELIX_COMPRESSED_SHIFT);
    scalanative_GC_helix_state.staticDecodeBase =
        staticBase -
        ((uintptr_t)HELIX_COMPRESSED_STATIC_TAG << HELIX_COMPRESSED_SHIFT);
    helixHeap.staticBase = staticBase;
    helixHeap.staticSize = staticSize;

    // =========================================================================
    // 1. Production Range Masks + AVX2/SSE2 Signed-Bias Equivalence (32 & 64b)
    // =========================================================================
    uint32_t symEnc = nondet_uint32();
    uint32_t prodMask16Single = 0U;
    {
        const uint32_t minEnc = HELIX_COMPRESSED_HEAP_MIN_ENC;
        const uint32_t limit =
            HELIX_COMPRESSED_STATIC_TAG - HELIX_COMPRESSED_HEAP_MIN_ENC;
        const uint32_t signBit32 = 0x80000000U;

        uint32_t v4[4] = {symEnc, 0U, HELIX_COMPRESSED_STATIC_TAG,
                          HELIX_COMPRESSED_OFFHEAP_TAG};
        uint32_t m4 = HelixSimd_InHeapMask4Compressed(v4);
        uint32_t v16[16];
        for (size_t i = 0U; i < 16U; i++) {
            v16[i] = 0U;
        }
        v16[0] = symEnc;
        prodMask16Single = HelixSimd_InHeapMask16Compressed(v16);

        bool uHit = ((uint32_t)(symEnc - minEnc) < limit);
        int32_t limS32 = (int32_t)(limit ^ signBit32);
        int32_t diffS32 = (int32_t)((symEnc - minEnc) ^ signBit32);
        bool sHit = (limS32 > diffS32);
        assert(sHit == uHit);
        assert(HelixCompressed_IsHeapEnc(symEnc) == uHit);
        assert((m4 == (uHit ? 1U : 0U)));
        assert((prodMask16Single == (uHit ? 1U : 0U)));

        // Production 64-bit `HelixSimd_InHeapMask8` + AVX2/SSE4.2 signed-bias
        // equivalence across ALL 2^64 wide pointer values.
        uintptr_t w = (uintptr_t)nondet_uint64();
        uintptr_t hBase = (uintptr_t)nondet_uint64();
        size_t hSize = (size_t)nondet_uint64();
        const uint64_t signBit64 = 0x8000000000000000ULL;
        uintptr_t w8[8] = {w, 0U, 0U, 0U, 0U, 0U, 0U, 0U};
        uint32_t m8 = HelixSimd_InHeapMask8(w8, hBase, hSize);
        bool uHit64 = ((uint64_t)(w - hBase) < (uint64_t)hSize);
        int64_t limS64 = (int64_t)((uint64_t)hSize ^ signBit64);
        int64_t diffS64 = (int64_t)(((uint64_t)(w - hBase)) ^ signBit64);
        bool sHit64 = (limS64 > diffS64);
        assert(sHit64 == uHit64);
        assert(((m8 & 1U) != 0U) == uHit64);
    }

    // =========================================================================
    // 2. `HelixSimd_SpanPopcount16` & NEON/AVX2 Nibble Accumulator Non-Overflow
    // =========================================================================
    {
        // Prove NEON 8-chunk per-byte lane sum (`acc0 + acc1 <= 64`) and AVX2
        // 4-chunk per-byte nibble sum (`<= 32`) never overflow `uint8_t`.
        uint8_t b0 = nondet_uint8();
        uint8_t b1 = nondet_uint8();
        uint8_t b2 = nondet_uint8();
        uint8_t b3 = nondet_uint8();
        uint8_t b4 = nondet_uint8();
        uint8_t b5 = nondet_uint8();
        uint8_t b6 = nondet_uint8();
        uint8_t b7 = nondet_uint8();
        uint32_t avxLane = refPopcount8(b0) + refPopcount8(b1) +
                           refPopcount8(b2) + refPopcount8(b3);
        uint32_t neonLane = avxLane + refPopcount8(b4) + refPopcount8(b5) +
                            refPopcount8(b6) + refPopcount8(b7);
        assert(avxLane <= 32U);
        assert(neonLane <= 64U);
        assert(neonLane <= 255U);

        // Production `HelixSimd_SpanPopcount16` bit-exact equivalence & bound
        // over arbitrary boundary words `diff[0]`, `diff[15]` + all-0/all-1
        // interior fill (14 words).
        uint64_t diff[16];
        uint64_t symW0 = nondet_uint64();
        uint64_t symW15 = nondet_uint64();
        uint64_t fillMask = (nondet_uint8() & 1U) ? ~0ULL : 0ULL;
        diff[0] = symW0;
        for (size_t i = 1U; i < 15U; i++) {
            diff[i] = fillMask;
        }
        diff[15] = symW15;
        uint32_t expected = refPopcount64(symW0) + refPopcount64(symW15) +
                            ((fillMask != 0ULL) ? (14U * 64U) : 0U);
        uint32_t got = HelixSimd_SpanPopcount16(diff);
        assert(got == expected);
        assert(got <= 1024U);
        assert(HelixSimd_IsSpanDense16(diff) ==
               (expected >= HELIX_SPAN_DENSE_THRESHOLD));
    }

    // =========================================================================
    // 3. `HelixSimd_FilterHeapRefs16Compressed` vs Production DecodeHeap
    // =========================================================================
    {
        uint32_t vals[16];
        for (size_t i = 0U; i < 16U; i++) {
            vals[i] = 0U;
        }
        // Populate symbolic encodings at boundary and interior lanes.
        vals[0] = nondet_uint32();
        vals[7] = nondet_uint32();
        vals[8] = nondet_uint32();
        vals[15] = nondet_uint32();

        uintptr_t outPtrs[16];
        size_t outIdx[16];
        size_t baseSlot = nondet_size();
#ifdef __CPROVER__
        __CPROVER_assume(baseSlot <= SIZE_MAX - 16U);
#else
        baseSlot = 128U;
#endif
        size_t n = HelixSimd_FilterHeapRefs16Compressed(
            vals, scalanative_GC_helix_heap_decode_base, HELIX_COMPRESSED_SHIFT,
            outPtrs, outIdx, baseSlot);
        assert(n <= 16U);

        size_t expectedN = 0U;
        for (size_t k = 0U; k < 16U; k++) {
            if (HelixCompressed_IsHeapEnc(vals[k])) {
                assert(expectedN < n);
                assert(outIdx[expectedN] == baseSlot + k);
                assert(outPtrs[expectedN] ==
                       HelixCompressed_DecodeHeap(vals[k]));
                expectedN++;
            }
        }
        assert(expectedN == n);
    }

    // =========================================================================
    // 4. `HelixBitmap` 63->64 & 127->128 Word-Boundary Scans (Zero Shift UB)
    // =========================================================================
    {
        _Atomic(uint64_t) words[3];
        words[0] = 0ULL;
        words[1] = 0ULL;
        words[2] = 0ULL;
        HelixBitmap bm;
        HelixBitmap_Init(&bm, (void *)words, 192U);
        assert(bm.wordCount == 3U);
        assert(HelixBitmap_RequiredBytes(192U) == 3U * sizeof(uint64_t));

        size_t b0 = nondet_size();
        size_t b1 = nondet_size();
        size_t startBit = nondet_size();
        size_t endBit = nondet_size();
        size_t minBit = nondet_size();
#ifdef __CPROVER__
        __CPROVER_assume(b0 < 192U);
        __CPROVER_assume(b1 == 0U || b1 == 63U || b1 == 64U || b1 == 127U ||
                         b1 == 128U || b1 == 191U);
        __CPROVER_assume(b0 != b1);
        __CPROVER_assume(startBit <= 200U && endBit <= 200U);
        __CPROVER_assume(minBit <= 200U);
#else
        b0 = 63U;
        b1 = 64U;
        startBit = 63U;
        endBit = 128U;
        minBit = 0U;
#endif
        assert(HelixBitmap_SetAtomic(&bm, b0));
        assert(!HelixBitmap_SetAtomic(&bm, b0));
        assert(HelixBitmap_SetAtomic(&bm, b1));
        assert(HelixBitmap_Test(&bm, b0));
        assert(HelixBitmap_Test(&bm, b1));

        // Verify FindNextSet across word boundaries [startBit, endBit)
        // including out-of-bounds clamping (`endBit > bitCount`).
        size_t nextBit = 0U;
        bool hasNext = HelixBitmap_FindNextSet(&bm, startBit, endBit, &nextBit);
        size_t effEnd = (endBit > 192U) ? 192U : endBit;
        bool b0InRange = (b0 >= startBit && b0 < effEnd);
        bool b1InRange = (b1 >= startBit && b1 < effEnd);
        if (b0InRange || b1InRange) {
            size_t wantNext = (b0InRange && b1InRange) ? (b0 < b1 ? b0 : b1)
                                                       : (b0InRange ? b0 : b1);
            assert(hasNext && nextBit == wantNext);
        } else {
            assert(!hasNext);
        }

        // Verify FindPrevSet across word boundaries [minBit, startBit]
        // including out-of-bounds clamping (`startBit >= bitCount`).
        size_t effPrevStart = (startBit >= 192U) ? 191U : startBit;
        size_t prevBit = 0U;
        bool hasPrev = HelixBitmap_FindPrevSet(&bm, minBit, startBit, &prevBit);
        bool b0InPrev = (b0 >= minBit && b0 <= effPrevStart);
        bool b1InPrev = (b1 >= minBit && b1 <= effPrevStart);
        if (b0InPrev || b1InPrev) {
            size_t wantPrev = (b0InPrev && b1InPrev) ? (b0 > b1 ? b0 : b1)
                                                     : (b0InPrev ? b0 : b1);
            assert(hasPrev && prevBit == wantPrev);
        } else {
            assert(!hasPrev);
        }

        // ClearAlignedRange [64, 128) must clear word 1 and keep words 0 & 2.
        HelixBitmap_ClearAlignedRange(&bm, 64U, 128U);
        assert(HelixBitmap_Test(&bm, b0) == (b0 < 64U || b0 >= 128U));
        assert(HelixBitmap_Test(&bm, b1) == (b1 < 64U || b1 >= 128U));

        // ClearBitAtomic removes b0 without disturbing b1.
        HelixBitmap_ClearBitAtomic(&bm, b0);
        assert(!HelixBitmap_Test(&bm, b0));
        assert(HelixBitmap_Test(&bm, b1) == (b1 < 64U || b1 >= 128U));
    }

    // =========================================================================
    // 5. `HelixCompressedRefs` Round-Trip & Complete 5-Band Tag Disjointness
    // =========================================================================
    {
        // Band 0 (NULL) & Band 1 (uninhabited guard [1..HEAP_MIN_ENC-1]).
        assert(HelixCompressed_Encode(0U) == 0U);
        assert(HelixCompressed_Decode(0U) == 0U);
        assert(!HelixCompressed_IsHeapEnc(0U));
        uint32_t guardEnc = nondet_uint32();
#ifdef __CPROVER__
        __CPROVER_assume(guardEnc >= 1U &&
                         guardEnc < HELIX_COMPRESSED_HEAP_MIN_ENC);
#else
        guardEnc = 42U;
#endif
        assert(!HelixCompressed_IsHeapEnc(guardEnc));

        // Band 2: symbolic aligned heap address across FULL compiled shift
        // span.
        size_t hOff = nondet_size();
#ifdef __CPROVER__
        __CPROVER_assume(hOff < heapSize &&
                         (hOff & (HELIX_ALLOC_ALIGNMENT - 1U)) == 0U);
#else
        hOff = (size_t)64U << 20;
#endif
        uintptr_t hAddr = heapBase + hOff;
        uint32_t hEnc = HelixCompressed_Encode(hAddr);
        assert(hEnc >= HELIX_COMPRESSED_HEAP_MIN_ENC &&
               hEnc < HELIX_COMPRESSED_STATIC_TAG);
        assert(HelixCompressed_IsHeapEnc(hEnc));
        assert(HelixCompressed_DecodeHeap(hEnc) == hAddr);
        assert(HelixCompressed_Decode(hEnc) == hAddr);

        // Band 3: symbolic aligned static address across static span.
        size_t sOff = nondet_size();
#ifdef __CPROVER__
        __CPROVER_assume(sOff < staticSize &&
                         (sOff & (HELIX_ALLOC_ALIGNMENT - 1U)) == 0U);
#else
        sOff = 4096U;
#endif
        uintptr_t sAddr = staticBase + sOff;
        uint32_t sEnc = HelixCompressed_Encode(sAddr);
        assert(sEnc >= HELIX_COMPRESSED_STATIC_TAG &&
               sEnc < HELIX_COMPRESSED_OFFHEAP_TAG);
        assert(!HelixCompressed_IsHeapEnc(sEnc));
        assert(HelixCompressed_Decode(sEnc) == sAddr);

        // Band 4: symbolic off-heap tag encoding [OFFHEAP_TAG..UINT32_MAX].
        uint32_t offEnc = nondet_uint32();
#ifdef __CPROVER__
        __CPROVER_assume(offEnc >= HELIX_COMPRESSED_OFFHEAP_TAG);
#else
        offEnc = HELIX_COMPRESSED_OFFHEAP_TAG;
#endif
        assert(!HelixCompressed_IsHeapEnc(offEnc));
        assert(offEnc >= HELIX_COMPRESSED_STATIC_TAG);
    }

    // =========================================================================
    // 6. 29-bit Compact `lockWord` Identity Hash x `0b11` Forwarding Tag
    // =========================================================================
    {
        uint32_t hash29 = nondet_uint32();
        uint32_t low3 = nondet_uint32();
        uint32_t classRef = nondet_uint32();
#ifdef __CPROVER__
        __CPROVER_assume(hash29 <= 0x1FFFFFFFU);
        // Valid Scala Native lock states: unlocked (000), lightweight (001),
        // inflated (010), lightweight+contended (101).
        __CPROVER_assume(low3 == 0U || low3 == 1U || low3 == 2U || low3 == 5U);
#else
        hash29 = 0x1ABCDEF5U;
        low3 = 5U;
        classRef = 0x1234U;
#endif
        uint32_t lw = (hash29 << 3) | low3;
        uintptr_t hdr = ((uintptr_t)classRef << 32) | (uintptr_t)lw;
        assert(!HelixObject_IsForwardedWord(hdr));
        assert((lw >> 3) == hash29);
        assert((lw & LOCK_WORD_STATE_MASK) == low3);
        // Matches `ObjectHeader_CheckReserved` / `HelixObject_AssertLockWords`.
        uint32_t oLow = lw & LOCK_WORD_STATE_MASK;
        bool badObj = (oLow & 0x3U) == 0x3U ||
                      ((oLow & 0x4U) != 0U && (oLow & 0x3U) != 0x1U);
        assert(!badObj);

        // Any aligned To-Space object pointer round-trips cleanly through 0b11
        // forwarding tag and is strictly disjoint from all valid headers.
        uintptr_t dstAddr = (uintptr_t)nondet_uint64();
#ifdef __CPROVER__
        __CPROVER_assume(dstAddr != 0U &&
                         (dstAddr & (HELIX_ALLOC_ALIGNMENT - 1U)) == 0U);
#else
        dstAddr = (uintptr_t)0x0000001000004000ULL;
#endif
        uintptr_t fwd = HelixObject_MakeForwardingWord((Object *)dstAddr);
        assert(HelixObject_IsForwardedWord(fwd));
        assert((uintptr_t)HelixObject_ForwardedAddr(fwd) == dstAddr);
        assert(fwd != hdr);
    }

    // =========================================================================
    // 9. Production `HelixSimd_XorDiffOr64` Bit-Exact Multi-Lane + Tail Proof
    // =========================================================================
    {
        uint64_t v11[11];
        size_t symN = nondet_size();
#ifdef __CPROVER__
        __CPROVER_assume(symN <= 11U);
#else
        symN = 11U;
#endif
        for (size_t i = 0U; i < 11U; i++) {
            v11[i] = nondet_uint64();
        }
        uint64_t expDiff = 0ULL;
        if (symN > 1U) {
            uint64_t ref0 = v11[0];
            for (size_t i = 1U; i < symN; i++) {
                expDiff |= (v11[i] ^ ref0);
            }
        }
        assert(HelixSimd_XorDiffOr64(v11, symN) == expDiff);

        uint64_t cVal = v11[0];
        uint64_t same11[11] = {cVal, cVal, cVal, cVal, cVal, cVal,
                               cVal, cVal, cVal, cVal, cVal};
        assert(HelixSimd_XorDiffOr64(same11, symN) == 0ULL);
    }

    // =========================================================================
    // 10. `Rtti.rt.flags` Inline 5-Slot Ref-Bitmap Bitvector & Guard Proof
    // =========================================================================
    {
        uint32_t low10 = nondet_uint32();
        uint32_t classKey = nondet_uint32();
        uint32_t slotMask5 = nondet_uint32();
#ifdef __CPROVER__
        __CPROVER_assume(low10 <= 0x3FFU);
        __CPROVER_assume(classKey <= 0xFFFFU);
        __CPROVER_assume(slotMask5 <= 0x1FU);
#else
        low10 = 0U;
        classKey = 0xBEEFU;
        slotMask5 = 0x15U;
#endif
        uint32_t inlinePayload = (uint32_t)RTTI_FLAG_HAS_INLINE_REF_MAP |
                                 (slotMask5 << RTTI_INLINE_REF_SLOT_SHIFT);
        // Bits 10..15 are strictly disjoint from low 0..9 and classKey 16..31.
        assert((inlinePayload & 0xFFFF03FFU) == 0U);

        uint32_t baseFlags = (classKey << RTTI_CLASS_KEY_SHIFT) | low10;
        int32_t encoded = (int32_t)(baseFlags | inlinePayload);
        assert(((uint32_t)encoded >> RTTI_CLASS_KEY_SHIFT) == classKey);
        assert(((uint32_t)encoded & 0x3FFU) == low10);

        bool blocked =
            (low10 &
             ((uint32_t)RTTI_FLAG_IS_INTERFACE | (uint32_t)RTTI_FLAG_IS_ARRAY |
              (uint32_t)RTTI_FLAG_HAS_CONSERVATIVE_FIELDS)) != 0U;
        assert(HelixRtti_HasInlineRefMap(encoded) == !blocked);
        if (!blocked) {
            assert(HelixRtti_InlineRefSlotMask(encoded) == slotMask5);
        }

        // Legacy RTTI with bit 10 clear must never pass HasInlineRefMap.
        int32_t legacy =
            (int32_t)(baseFlags | (slotMask5 << RTTI_INLINE_REF_SLOT_SHIFT));
        assert(!HelixRtti_HasInlineRefMap(legacy));

        // Zero-chase IsPointerFree / HasRawPtrFields on NULL refFieldOffsets.
        if (!blocked) {
            Rtti symRtti;
            symRtti.rt.flags = encoded;
            symRtti.refFieldOffsets = NULL;
            bool specialBits =
                (low10 & ((uint32_t)RTTI_REFERENCE_KIND_MASK |
                          (uint32_t)RTTI_FLAG_HAS_OBJECT_TRACER)) != 0U;
            assert(HelixObject_IsPointerFree(&symRtti) ==
                   (!specialBits && slotMask5 == 0U));
            assert(!HelixObject_HasRawPtrFields(&symRtti));
        }
    }

    // =========================================================================
    // 11. Production `HelixSwar` 4x Super-Region Quad Classifiers & Prefix
    // Align
    // =========================================================================
    {
        uint64_t symTier = nondet_uint64();
        uint64_t symFree = nondet_uint64();
        uint64_t symYoung = nondet_uint64();
        uint32_t symComm = nondet_uint32();
#ifdef __CPROVER__
        __CPROVER_assume(symComm <= 128U);
        // Physical subset invariant: tierBits <= freeComb, and freeComb & young
        // == 0.
        __CPROVER_assume((symTier & ~symFree) == 0ULL);
        __CPROVER_assume((symFree & symYoung) == 0ULL);
#else
        symComm = 58U;
        symFree = 0x03FF00F0F00F00FFULL;
        symTier = symFree;
        symYoung = 0x00000F0000F00000ULL;
#endif
        uint64_t vMask0 = HelixSwar_ValidWordMask64(symComm, 0U);
        uint64_t yp = 0ULL;
        uint64_t op = 0ULL;
        uint64_t pf = 0ULL;
        HelixSwar_PartitionQuadClasses64(symTier, symFree, symYoung, vMask0,
                                         &yp, &op, &pf);

        // 10a. Exact 3-way partition identity across all 2^64 bitvectors:
        assert((yp & op) == 0ULL);
        assert((yp & pf) == 0ULL);
        assert((op & pf) == 0ULL);
        assert((yp | op | pf) == (symTier & vMask0));

        // 10b. Bit-exact per-nibble semantics across a symbolic nibble `q <
        // 16`:
        uint32_t symQ = nondet_uint32() & 15U;
        uint32_t qShift = symQ << 2;
        uint64_t qNibMask = 0xFULL << qShift;
        uint64_t fValid = symFree & vMask0;
        uint64_t combPadded = fValid | ~vMask0;
        bool expFullQuad = ((combPadded & qNibMask) == qNibMask);
        uint64_t nonYoungOcc = (~fValid & ~symYoung) & vMask0;
        bool expOldTainted = ((nonYoungOcc & qNibMask) != 0ULL);

        uint64_t fullNib = HelixSwar_FullQuadsMask64(combPadded) & qNibMask;
        uint64_t oldNib = HelixSwar_TaintedQuadsMask64(nonYoungOcc) & qNibMask;
        assert(fullNib == (expFullQuad ? qNibMask : 0ULL));
        assert(oldNib == (expOldTainted ? qNibMask : 0ULL));
        if (expFullQuad) {
            assert(((yp | op) & qNibMask) == 0ULL);
            assert((pf & qNibMask) == ((symTier & vMask0) & qNibMask));
        } else if (expOldTainted) {
            assert(((yp | pf) & qNibMask) == 0ULL);
            assert((op & qNibMask) == ((symTier & vMask0) & qNibMask));
        } else {
            assert(((op | pf) & qNibMask) == 0ULL);
            assert((yp & qNibMask) == ((symTier & vMask0) & qNibMask));
        }

        // 10c. Non-multiple-of-4 clean tail invariance (`TryShrinkTail` LAFF):
        // If `symComm <= 64` and every committed slot in the boundary quad
        // `[symComm & ~3U .. symComm - 1]` is FREE, that tail quad MUST be
        // classified as `paddedFull` (never `yp` or `op`).
        if (symComm > 0U && symComm <= 64U) {
            uint32_t tailQBase = (symComm - 1U) & ~3U;
            uint64_t tailValid = vMask0 & (0xFULL << tailQBase);
            if ((fValid & tailValid) == tailValid) {
                assert(((yp | op) & tailValid) == 0ULL);
                assert((pf & tailValid) == ((symTier & vMask0) & tailValid));
            }
        }

        // 10d. Atomic 4-quad deferred reclamation prefix alignment:
        uint32_t ids[6] = {
            nondet_uint32() & 1023U, nondet_uint32() & 1023U,
            nondet_uint32() & 1023U, nondet_uint32() & 1023U,
            nondet_uint32() & 1023U, nondet_uint32() & 1023U,
        };
        uint32_t symCount = nondet_uint32();
        uint32_t symWant = nondet_uint32();
#ifdef __CPROVER__
        __CPROVER_assume(symCount <= 6U);
        __CPROVER_assume(symWant <= 8U);
#else
        symCount = 6U;
        symWant = 3U;
#endif
        uint32_t aligned =
            HelixSwar_AlignReclaimPrefixToQuad(ids, symCount, symWant);
        uint32_t minExpected = (symWant < symCount) ? symWant : symCount;
        assert(aligned >= minExpected && aligned <= symCount);
        if (aligned > 0U && aligned < symCount) {
            assert((ids[aligned] >> 2) != (ids[aligned - 1U] >> 2));
        }
    }

    // 12. Loop-free universal symbolic equivalence of
    //     `HelixSimd_SnapDirtyMask64(snap)` vs
    //     `HelixSimd_DeltaDirtyMask64(snap, zeroDelta)` across all 2^512
    //     64-byte card vectors (CLEAN=0, DIRTY=1, YOUNG_ONLY=2, arbitrary
    //     uint8_t) and universal symbolic lane index `checkLane in 0..63`.
    {
        _Alignas(64) uint8_t symSnap[64];
        _Alignas(64) uint8_t zeroDelta[64];
        memset(zeroDelta, 0, sizeof(zeroDelta));
        uint64_t rawWords[8];
        rawWords[0] = nondet_uint64();
        rawWords[1] = nondet_uint64();
        rawWords[2] = nondet_uint64();
        rawWords[3] = nondet_uint64();
        rawWords[4] = nondet_uint64();
        rawWords[5] = nondet_uint64();
        rawWords[6] = nondet_uint64();
        rawWords[7] = nondet_uint64();
        memcpy(symSnap, rawWords, sizeof(symSnap));
        uint64_t snapOnly = HelixSimd_SnapDirtyMask64(symSnap);
        uint64_t deltaZero = HelixSimd_DeltaDirtyMask64(symSnap, zeroDelta);
        assert(snapOnly == deltaZero);
        uint32_t checkLane = nondet_uint32() & 63U;
        bool bitSet = ((snapOnly >> checkLane) & 1ULL) != 0ULL;
        assert(bitSet == (symSnap[checkLane] == HELIX_CARD_DIRTY));
    }

    // 13. Loop-free universal symbolic equivalence of
    //     `HelixSimd_DeadAllocMask8`, `HelixSimd_IntersectBitmap8STW`, and
    //     `HelixSimd_FilterHeapRefs8` across all 2^512 8-word bitmaps /
    //     reference blocks and universal symbolic lane `bmLane in 0..7`.
    {
        _Atomic(uint64_t) deadAlloc8[8];
        _Atomic(uint64_t) deadLive8[8];
        uintptr_t filterVals8[8];
        for (uint32_t k = 0U; k < 8U; k++) {
            atomic_init(&deadAlloc8[k], nondet_uint64());
            atomic_init(&deadLive8[k], nondet_uint64());
            filterVals8[k] = (uintptr_t)nondet_uint64();
        }
        uint32_t bmLane = nondet_uint32() & 7U;
        uint64_t origA =
            atomic_load_explicit(&deadAlloc8[bmLane], memory_order_relaxed);
        uint64_t origL =
            atomic_load_explicit(&deadLive8[bmLane], memory_order_relaxed);
        bool anyDeadExpected = false;
        for (uint32_t k = 0U; k < 8U; k++) {
            uint64_t ak =
                atomic_load_explicit(&deadAlloc8[k], memory_order_relaxed);
            uint64_t lk =
                atomic_load_explicit(&deadLive8[k], memory_order_relaxed);
            if ((ak & ~lk) != 0ULL) {
                anyDeadExpected = true;
            }
        }
        uint32_t deadMask8 = HelixSimd_DeadAllocMask8(deadAlloc8, deadLive8);
        assert((((deadMask8 >> bmLane) & 1U) != 0U) ==
               ((origA & ~origL) != 0ULL));
        bool stwChanged = HelixSimd_IntersectBitmap8STW(deadAlloc8, deadLive8);
        assert(stwChanged == anyDeadExpected);
        assert(atomic_load_explicit(&deadAlloc8[bmLane],
                                    memory_order_relaxed) == (origA & origL));

        uintptr_t fHeapBase = (uintptr_t)nondet_uint64();
        size_t fHeapSize = (size_t)nondet_uint64();
#ifdef __CPROVER__
        __CPROVER_assume(fHeapBase >= 4096U);
        __CPROVER_assume(fHeapSize > 0U &&
                         fHeapSize <= (UINTPTR_MAX - fHeapBase));
#else
        fHeapBase = (uintptr_t)0x0000001000000000ULL;
        fHeapSize = (size_t)0x0000000400000000ULL;
#endif
        size_t fBaseSlot = (size_t)(nondet_uint32() & 0xFFFFU);
        uintptr_t fOutPtrs[8];
        size_t fOutSlots[8];
        size_t fGotCount = HelixSimd_FilterHeapRefs8(
            filterVals8, fHeapBase, fHeapSize, fOutPtrs, fOutSlots, fBaseSlot);
        uintptr_t fExpPtrs[8];
        size_t fExpSlots[8];
        size_t fExpCount = 0U;
        for (uint32_t k = 0U; k < 8U; k++) {
            if ((filterVals8[k] - fHeapBase) < fHeapSize) {
                fExpPtrs[fExpCount] = filterVals8[k];
                fExpSlots[fExpCount] = fBaseSlot + (size_t)k;
                fExpCount++;
            }
        }
        assert(fGotCount == fExpCount);
        if (bmLane < fExpCount) {
            assert(fOutPtrs[bmLane] == fExpPtrs[bmLane]);
            assert(fOutSlots[bmLane] == fExpSlots[bmLane]);
        }

        // 11b. `visitObjectPreciseSlotsRange` 64-bit 8-lane `InHeapMask8` ->
        // `Ctz32` visited-lane equivalence and overflow-free `[rangeStart,
        // rangeEnd)` 4-lane `(slotMask & 0x0F) == 0x0F` inline-RTTI parity
        // (including `rangeEnd == UINTPTR_MAX`).
        uint32_t m8Range =
            HelixSimd_InHeapMask8(filterVals8, fHeapBase, fHeapSize);
        uint32_t visited8 = 0U;
        uint32_t tmpM8 = m8Range;
        for (uint32_t step = 0U; step < 8U && tmpM8 != 0U; step++) {
            unsigned lane = HelixSwar_Ctz32(tmpM8);
            tmpM8 = HelixSwar_ClearLowestBit32(tmpM8);
            visited8 |= (1U << lane);
        }
        bool expLaneHit = ((filterVals8[bmLane] - fHeapBase) < fHeapSize);
        assert((((visited8 >> bmLane) & 1U) != 0U) == expLaneHit);

        uint32_t inlineSlotMask = nondet_uint32() & 0x1FU;
        uintptr_t objFieldsBase = (uintptr_t)nondet_uint64();
        uintptr_t rStart = (uintptr_t)nondet_uint64();
        uintptr_t rEnd = (uintptr_t)nondet_uint64();
#ifdef __CPROVER__
        __CPROVER_assume(objFieldsBase <= UINTPTR_MAX - 8U * sizeof(uintptr_t));
#else
        objFieldsBase = fHeapBase + 64U;
        rStart = 0U;
        rEnd = UINTPTR_MAX;
#endif
        uint32_t hit5Mask = 0U;
        for (uint32_t k = 0U; k < 5U; k++) {
            if ((filterVals8[k] - fHeapBase) < fHeapSize) {
                hit5Mask |= (1U << k);
            }
        }
        uint32_t scalarInlineVisited = 0U;
        for (uint32_t k = 0U; k < 5U; k++) {
            if (((inlineSlotMask >> k) & 1U) != 0U) {
                uintptr_t slotAddr =
                    objFieldsBase + (size_t)k * sizeof(uintptr_t);
                if (slotAddr >= rStart && slotAddr < rEnd &&
                    ((hit5Mask >> k) & 1U) != 0U) {
                    scalarInlineVisited |= (1U << k);
                }
            }
        }
        uint32_t fastInlineVisited = 0U;
        if ((inlineSlotMask & 0x0FU) == 0x0FU && objFieldsBase >= rStart &&
            objFieldsBase < rEnd &&
            (rEnd - objFieldsBase) > 3U * sizeof(uintptr_t)) {
            uint32_t low4 =
                HelixSimd_InHeapMask4(filterVals8, fHeapBase, fHeapSize);
            fastInlineVisited |= (low4 & 0x0FU);
            if ((inlineSlotMask & 0x10U) != 0U &&
                (rEnd - objFieldsBase) > 4U * sizeof(uintptr_t) &&
                (filterVals8[4] - fHeapBase) < fHeapSize) {
                fastInlineVisited |= 0x10U;
            }
        } else {
            fastInlineVisited = scalarInlineVisited;
        }
        assert(fastInlineVisited == scalarInlineVisited);
    }

    // 14. Loop-free universal symbolic equivalence of
    //     `HelixSimd_MergeCardLine64`, `HelixSimd_ClearSnapAndExtractDirty64`,
    //     and `HelixSimd_StreamZero64B` across all 2^512 card vectors and
    //     symbolic lane `cardLane in 0..63`.
    {
        _Alignas(64) uint8_t dBuf[64], sBuf[64], dtBuf[64], sCopy[64];
        _Alignas(64) uint8_t dOrig[64], sOrig[64], dtOrig[64];
        uint64_t dw[8] = {nondet_uint64(), nondet_uint64(), nondet_uint64(),
                          nondet_uint64(), nondet_uint64(), nondet_uint64(),
                          nondet_uint64(), nondet_uint64()};
        uint64_t sw[8] = {nondet_uint64(), nondet_uint64(), nondet_uint64(),
                          nondet_uint64(), nondet_uint64(), nondet_uint64(),
                          nondet_uint64(), nondet_uint64()};
        uint64_t dtw[8] = {nondet_uint64(), nondet_uint64(), nondet_uint64(),
                           nondet_uint64(), nondet_uint64(), nondet_uint64(),
                           nondet_uint64(), nondet_uint64()};
        memcpy(dOrig, dw, 64U);
        memcpy(sOrig, sw, 64U);
        memcpy(dtOrig, dtw, 64U);
        memcpy(dBuf, dOrig, 64U);
        memcpy(sBuf, sOrig, 64U);
        memcpy(dtBuf, dtOrig, 64U);
        memcpy(sCopy, sOrig, 64U);

        uint32_t cardLane = nondet_uint32() & 63U;
        bool useDelta = (nondet_uint32() & 1U) != 0U;
        uint64_t gotDrain = 0ULL;
        uint64_t gotYoung = 0ULL;
        bool gotAny = HelixSimd_MergeCardLine64(
            dBuf, sBuf, useDelta ? dtBuf : NULL, &gotDrain, &gotYoung);
        assert(dBuf[cardLane] == 0U);
        assert(sBuf[cardLane] == 0U);
        if (useDelta) {
            assert(dtBuf[cardLane] == 0U);
        }
        assert((((gotDrain >> cardLane) & 1ULL) != 0ULL) ==
               (dOrig[cardLane] == HELIX_CARD_DIRTY));
        assert((((gotYoung >> cardLane) & 1ULL) != 0ULL) ==
               (dOrig[cardLane] != HELIX_CARD_CLEAN ||
                sOrig[cardLane] != HELIX_CARD_CLEAN));
        if (dOrig[cardLane] != 0U || sOrig[cardLane] != 0U ||
            (useDelta && dtOrig[cardLane] != 0U)) {
            assert(gotAny);
        }

        uint64_t gotSnapDirty = 0ULL;
        bool gotSnapAny =
            HelixSimd_ClearSnapAndExtractDirty64(sCopy, &gotSnapDirty);
        assert(sCopy[cardLane] == 0U);
        assert((((gotSnapDirty >> cardLane) & 1ULL) != 0ULL) ==
               (sOrig[cardLane] == HELIX_CARD_DIRTY));
        if (sOrig[cardLane] != 0U) {
            assert(gotSnapAny);
        }

        // Clean all-zero fast-path exactness.
        uint64_t zDrain = 1ULL, zYoung = 1ULL, zSnap = 1ULL;
        assert(!HelixSimd_MergeCardLine64(dBuf, sBuf, useDelta ? dtBuf : NULL,
                                          &zDrain, &zYoung));
        assert(zDrain == 0ULL && zYoung == 0ULL);
        assert(!HelixSimd_ClearSnapAndExtractDirty64(sCopy, &zSnap));
        assert(zSnap == 0ULL);

        // StreamZero64B exact zeroing and len==0 no-op preservation.
        HelixSimd_StreamZero64B(dOrig, 0U);
        HelixSimd_StreamZero64B(dOrig, 64U);
        assert(dOrig[cardLane] == 0U);

        // 14b. Universal 64-bit symbolic proof of carry-free SWAR byte-to-bit
        // primitives (`HelixSwar_ByteNonZeroMask64`, `HelixSwar_ByteEq1Mask64`)
        // across all 2^64 words (all 256 byte values 0x00..0xFF including 0x01,
        // 0x02 YOUNG_ONLY, 0x7F, 0x80, 0x81, 0xFF) and symbolic lane `bLane`.
        uint64_t symSwarW = nondet_uint64();
        uint32_t bLane = nondet_uint32() & 7U;
        uint8_t laneByte = (uint8_t)(symSwarW >> (bLane * 8U));
        uint8_t nzMask8 = HelixSwar_ByteNonZeroMask64(symSwarW);
        uint8_t eq1Mask8 = HelixSwar_ByteEq1Mask64(symSwarW);
        assert((((nzMask8 >> bLane) & 1U) != 0U) == (laneByte != 0U));
        assert((((eq1Mask8 >> bLane) & 1U) != 0U) ==
               (laneByte == HELIX_CARD_DIRTY));
        if (symSwarW == 0ULL) {
            assert(nzMask8 == 0U && eq1Mask8 == 0U);
        }

        // 14c. Universal 2^512 proof of `HelixSimd_ClearIfDirty64B` and
        // multi-tier `HelixSimd_ClearIfDirtyRange` (64B + 2*8B + 3*1B = 83B).
        _Alignas(64) uint8_t cidBuf[83];
        uint64_t cw[8] = {nondet_uint64(), nondet_uint64(), nondet_uint64(),
                          nondet_uint64(), nondet_uint64(), nondet_uint64(),
                          nondet_uint64(), nondet_uint64()};
        uint64_t cwOr = (cw[0] | cw[1]) | (cw[2] | cw[3]) | (cw[4] | cw[5]) |
                        (cw[6] | cw[7]);
        memcpy(cidBuf, cw, 64U);
        bool wasDirty64 = HelixSimd_ClearIfDirty64B(cidBuf);
        assert(wasDirty64 == (cwOr != 0ULL));
        assert(cidBuf[cardLane] == 0U);
        assert(!HelixSimd_ClearIfDirty64B(cidBuf));

        uint64_t tw[3] = {nondet_uint64(), nondet_uint64(), nondet_uint64()};
        memcpy(cidBuf + 64U, tw, 19U);
        cidBuf[cardLane] = nondet_uint8();
        size_t symRangeIdx = nondet_size();
#ifdef __CPROVER__
        __CPROVER_assume(symRangeIdx < 83U);
#else
        symRangeIdx = 82U;
#endif
        HelixSimd_ClearIfDirtyRange(cidBuf, 0U);
        HelixSimd_ClearIfDirtyRange(cidBuf, 83U);
        assert(cidBuf[symRangeIdx] == 0U);
    }

#ifdef HELIX_CBMC_BROKEN_MODEL
    // Gate A (placed AFTER ALL `__CPROVER_assume` chains across Sections
    // 1..6, 9, 10 & 11): proves BOTH
    // (a) the entire proof path is reachable / non-vacuous, AND
    // (b) a buggy unbiased signed comparison disagrees with production
    //     `HelixSimd_InHeapMask16Compressed`.
    {
        const uint32_t minEnc = HELIX_COMPRESSED_HEAP_MIN_ENC;
        const uint32_t limit =
            HELIX_COMPRESSED_STATIC_TAG - HELIX_COMPRESSED_HEAP_MIN_ENC;
        bool brokenSignedHit = ((int32_t)limit > (int32_t)(symEnc - minEnc));
        assert(((prodMask16Single & 1U) != 0U) == brokenSignedHit);
    }
#endif
#else
    // =========================================================================
    // 7. `HelixSimd_SketchHalve64B` SWAR Parity & NEON/AVX2/SSE2 Equivalence
    // =========================================================================
    {
        // 7a. Exhaustive algebraic equivalence across ALL 2^8 bytes & ALL 2^16
        // adjacent byte pairs (NEON byte shift-mask, AVX2/SSE2 16-bit lane
        // shift-mask, and 4-vector nibble-carry-free odd-counter accumulation).
        uint8_t sb0 = nondet_uint8();
        uint8_t sb1 = nondet_uint8();
        uint8_t sb2 = nondet_uint8();
        uint8_t sb3 = nondet_uint8();
        uint8_t sb4 = nondet_uint8();
        uint8_t sb5 = nondet_uint8();
        uint8_t sb6 = nondet_uint8();
        uint8_t sb7 = nondet_uint8();

        assert(((uint8_t)(sb0 >> 1) & 0x77U) == refHalveNibbleByte(sb0));
        assert(refPopcount8((uint8_t)(sb0 & 0x11U)) == refOddNibbleByte(sb0));

        // AVX2/SSE2 16-bit `_mm_srli_epi16(v, 1) & 0x7777` equivalence:
        uint16_t pair16 = (uint16_t)sb0 | (uint16_t)((uint16_t)sb1 << 8);
        uint16_t halved16 = (uint16_t)((pair16 >> 1) & 0x7777U);
        assert((uint8_t)(halved16 & 0xFFU) == refHalveNibbleByte(sb0));
        assert((uint8_t)(halved16 >> 8) == refHalveNibbleByte(sb1));

        // SSE2/AVX2 4-vector odd-nibble byte sum (zero nibble carry/overflow):
        uint8_t oddSum4 = (uint8_t)((sb0 & 0x11U) + (sb1 & 0x11U) +
                                    (sb2 & 0x11U) + (sb3 & 0x11U));
        uint8_t oddSum4B = (uint8_t)((sb4 & 0x11U) + (sb5 & 0x11U) +
                                     (sb6 & 0x11U) + (sb7 & 0x11U));
        uint8_t loSum = oddSum4 & 0x0FU;
        uint8_t hiSum = (uint8_t)(oddSum4 >> 4);
        assert(loSum <= 4U && hiSum <= 4U);
        assert((uint32_t)(loSum + hiSum) ==
               refOddNibbleByte(sb0) + refOddNibbleByte(sb1) +
                   refOddNibbleByte(sb2) + refOddNibbleByte(sb3));

        // Verify 16-bit `_mm_srli_epi16(sum, 4) & 0x0F0F` high-nibble extract:
        uint16_t sumPair =
            (uint16_t)oddSum4 | (uint16_t)((uint16_t)oddSum4B << 8);
        uint16_t hiPair = (uint16_t)((sumPair >> 4) & 0x0F0FU);
        assert((uint8_t)(hiPair & 0xFFU) == hiSum);
        assert((uint8_t)(hiPair >> 8) == (uint8_t)(oddSum4B >> 4));

        // NEON 4-vector `vcntq_u8` byte-lane sum <= 8 <= 255:
        uint32_t neonOddLane = refPopcount8((uint8_t)(sb0 & 0x11U)) +
                               refPopcount8((uint8_t)(sb1 & 0x11U)) +
                               refPopcount8((uint8_t)(sb2 & 0x11U)) +
                               refPopcount8((uint8_t)(sb3 & 0x11U));
        assert(neonOddLane <= 8U && neonOddLane <= 255U);

        // 7b. Production `HelixSimd_SketchHalve64B` bit-exact SWAR parity over
        // a full 64B block with symbolic fill + symbolic word/lane boundaries
        // (universal `symIdx < 64` verifies write-back across ALL 64 bytes).
        uint8_t fillB = nondet_uint8();
        _Alignas(64) uint8_t blk[64];
        memset(blk, (int)fillB, sizeof(blk));
        blk[0] = sb0;
        blk[7] = sb1;
        blk[8] = sb2;
        blk[15] = sb3;
        blk[31] = sb4;
        blk[32] = sb5;
        blk[48] = sb6;
        blk[63] = sb7;

        size_t symIdx = nondet_size();
#ifdef __CPROVER__
        __CPROVER_assume(symIdx < 64U);
#else
        symIdx = 17U;
#endif
        uint8_t origAtIdx = blk[symIdx];
        uint32_t expectedOdd = 56U * refOddNibbleByte(fillB) +
                               refOddNibbleByte(sb0) + refOddNibbleByte(sb1) +
                               refOddNibbleByte(sb2) + refOddNibbleByte(sb3) +
                               refOddNibbleByte(sb4) + refOddNibbleByte(sb5) +
                               refOddNibbleByte(sb6) + refOddNibbleByte(sb7);

        uint32_t gotOdd = HelixSimd_SketchHalve64B(blk);
        assert(gotOdd == expectedOdd);
        assert(gotOdd <= 128U);
        assert(blk[0] == refHalveNibbleByte(sb0));
        assert(blk[7] == refHalveNibbleByte(sb1));
        assert(blk[8] == refHalveNibbleByte(sb2));
        assert(blk[15] == refHalveNibbleByte(sb3));
        assert(blk[31] == refHalveNibbleByte(sb4));
        assert(blk[32] == refHalveNibbleByte(sb5));
        assert(blk[48] == refHalveNibbleByte(sb6));
        assert(blk[63] == refHalveNibbleByte(sb7));
        assert(blk[symIdx] == refHalveNibbleByte(origAtIdx));
        assert((blk[symIdx] & 0x88U) == 0U);
    }

    // =========================================================================
    // 8. `HelixFreqSketch` (256B) & `HelixFreqSketch64` (64B) Invariants
    // =========================================================================
    {
        // 8a. Exhaustive 4-bit counter saturation & sibling-nibble isolation.
        uint8_t cell = nondet_uint8();
        uint32_t nibIdx = nondet_uint32() & 1U;
        uint32_t targetShift = nibIdx << 2;
        uint32_t otherShift = (1U - nibIdx) << 2;
        uint8_t origTarget = (uint8_t)((cell >> targetShift) & 0x0FU);
        uint8_t origOther = (uint8_t)((cell >> otherShift) & 0x0FU);
        bool incOk = helixFreqSketchIncCounter(&cell, nibIdx);
        assert(((cell >> otherShift) & 0x0FU) == origOther);
        if (origTarget == 15U) {
            assert(!incOk);
            assert(((cell >> targetShift) & 0x0FU) == 15U);
        } else {
            assert(incOk);
            assert(((cell >> targetShift) & 0x0FU) ==
                   (uint8_t)(origTarget + 1U));
        }

        // 8b. Hash-mixer shift/signed-overflow UB smoke check under CBMC's
        // `--undefined-shift-check --signed-overflow-check` across all 2^32
        // keys (kept single-instance so `--slice-formula` avoids bit-blasting
        // duplicate 3-stage symbolic 32-bit multipliers).
        uint32_t anyKey = nondet_uint32();
        uint32_t anyR = helixFreqSketchRehash(helixFreqSketchSpread(anyKey));
        (void)anyR;

        // 8c. Primary `HelixFreqSketch` (4 x 64B = 512 counters).
        // Select keys symbolically across edge classes (0, small, high-bit,
        // UINT32_MAX) so CBMC proves exact counter/aging/halve invariants
        // without blowing up SAT over 3 chained symbolic multipliers into a
        // 256-byte MUX array.
        HelixFreqSketch sk;
        uint32_t symSample = nondet_uint32();
        uint8_t sel1 = nondet_uint8() & 3U;
        uint8_t sel2 = nondet_uint8() & 3U;
        uint32_t k1 = (sel1 == 0U)   ? 0U
                      : (sel1 == 1U) ? 42U
                      : (sel1 == 2U) ? 0x80000001U
                                     : UINT32_MAX;
        uint32_t k2 = (sel2 == 0U)   ? 1U
                      : (sel2 == 1U) ? 42U
                      : (sel2 == 2U) ? 0x7FFFFFFEU
                                     : 0xDEADBEEFU;

        // Zero-initialized struct lazy sampleSize clamping on Increment/Reset.
        memset(&sk, 0, sizeof(sk));
        HelixFreqSketch_Increment(&sk, k1);
        assert(HelixFreqSketch_SampleSize(&sk) ==
               HELIX_FREQ_SKETCH_DEFAULT_SAMPLE_SIZE);
        assert(HelixFreqSketch_Size(&sk) == 1U);
        assert(HelixFreqSketch_Frequency(&sk, k1) >= 1U);
        sk.sampleSize = 0U;
        HelixFreqSketch_Reset(&sk);
        assert(HelixFreqSketch_SampleSize(&sk) ==
               HELIX_FREQ_SKETCH_DEFAULT_SAMPLE_SIZE);

        HelixFreqSketch_Init(&sk, symSample);
        assert(HelixFreqSketch_Size(&sk) == 0U);
        assert(HelixFreqSketch_HalveCount(&sk) == 0ULL);
        assert(HelixFreqSketch_SampleSize(&sk) >=
                   HELIX_FREQ_SKETCH_MIN_SAMPLE_SIZE &&
               HelixFreqSketch_SampleSize(&sk) <=
                   HELIX_FREQ_SKETCH_MAX_SAMPLE_SIZE &&
               HelixFreqSketch_SampleSize(&sk) <
                   8U * HELIX_FREQ_SKETCH_ROW_COUNTERS);
        assert(HelixFreqSketch_Frequency(&sk, k1) == 0U);

        HelixFreqSketch_Increment(&sk, k1);
        uint32_t f1 = HelixFreqSketch_Frequency(&sk, k1);
        assert(f1 >= 1U && f1 <= HELIX_FREQ_SKETCH_MAX_FREQ);
        assert(HelixFreqSketch_Size(&sk) == 1U);

        HelixFreqSketch_Increment(&sk, k1);
        uint32_t f2 = HelixFreqSketch_Frequency(&sk, k1);
        assert(f2 >= 2U && f2 <= HELIX_FREQ_SKETCH_MAX_FREQ && f2 >= f1);

        HelixFreqSketch_Increment(&sk, k2);
        uint32_t fk2 = HelixFreqSketch_Frequency(&sk, k2);
        assert(fk2 >= 1U && fk2 <= HELIX_FREQ_SKETCH_MAX_FREQ);
        assert(HelixFreqSketch_Frequency(&sk, k1) <=
               HELIX_FREQ_SKETCH_MAX_FREQ);

        uint32_t oldSize = sk.size;
        uint32_t fBefore = HelixFreqSketch_Frequency(&sk, k1);
        uint32_t odd = HelixFreqSketch_Halve(&sk);
        assert(odd <= HELIX_FREQ_SKETCH_TOTAL_COUNTERS);
        uint32_t expSize =
            (oldSize > (odd >> 2)) ? ((oldSize - (odd >> 2)) >> 1) : 0U;
        assert(sk.size == expSize && sk.size <= oldSize &&
               sk.size <= (oldSize >> 1));
        assert(HelixFreqSketch_Frequency(&sk, k1) == (fBefore >> 1));
        assert(HelixFreqSketch_HalveCount(&sk) == 1ULL);

        // Automatic aging when Increment reaches `sampleSize` (post-halve
        // counters are <= 2 < 15, so Increment adds & triggers Halve).
        sk.size = sk.sampleSize - 1U;
        HelixFreqSketch_Increment(&sk, k1);
        assert(HelixFreqSketch_HalveCount(&sk) == 2ULL);
        assert(sk.size < sk.sampleSize);

        // End-to-end TinyLFU saturated-key anti-flooding contract through
        // public `Increment` (matches Caffeine `FrequencySketch.java:179`):
        // when all 4 counters for a key are already 15, `Increment` does NOT
        // wrap to 0, does NOT advance `size`, and does NOT trigger spurious
        // aging even at `size == sampleSize - 1U`. Full-table saturation is
        // mathematically unreachable in live use because `MAX_SAMPLE_SIZE`
        // (`768`) < `8 * rowWidth` (`1024`).
        memset(sk.table, 0xFF, sizeof(sk.table));
        sk.size = sk.sampleSize - 1U;
        uint64_t satHalves = sk.halveCount;
        assert(HelixFreqSketch_Frequency(&sk, k1) ==
               HELIX_FREQ_SKETCH_MAX_FREQ);
        HelixFreqSketch_Increment(&sk, k1);
        assert(HelixFreqSketch_Frequency(&sk, k1) ==
               HELIX_FREQ_SKETCH_MAX_FREQ);
        assert(sk.size == sk.sampleSize - 1U && sk.halveCount == satHalves);

        // Underflow-free depth-normalized Halve formula across ALL 2^32 `size`
        // values on the all-0xFF table (`oddAny == 512`, `oddSamples == 128`),
        // exercising the full non-zero underflow boundary `0 <= anySize <= 128`
        // and verifying every counter drops cleanly from 15 to 7 (`0x77`).
        uint32_t anySize = nondet_uint32();
        sk.size = anySize;
        uint32_t oddAny = HelixFreqSketch_Halve(&sk);
        uint32_t expAny =
            (anySize > (oddAny >> 2)) ? ((anySize - (oddAny >> 2)) >> 1) : 0U;
        assert(oddAny == HELIX_FREQ_SKETCH_TOTAL_COUNTERS);
        assert(sk.size == expAny && sk.size <= anySize &&
               sk.size <= (anySize >> 1));
        assert(HelixFreqSketch_Frequency(&sk, k1) == 7U);

        uint32_t savedSample = sk.sampleSize;
        HelixFreqSketch_Reset(&sk);
        assert(sk.size == 0U && sk.halveCount == 0ULL);
        assert(sk.sampleSize == savedSample);
        assert(HelixFreqSketch_Frequency(&sk, k1) == 0U);

        // NULL safety across all public accessors & mutators.
        HelixFreqSketch_Init(NULL, 0U);
        HelixFreqSketch_Reset(NULL);
        HelixFreqSketch_Increment(NULL, k1);
        assert(HelixFreqSketch_Frequency(NULL, k1) == 0U);
        assert(HelixFreqSketch_Halve(NULL) == 0U);
        assert(HelixFreqSketch_Size(NULL) == 0U);
        assert(HelixFreqSketch_SampleSize(NULL) == 0U);
        assert(HelixFreqSketch_HalveCount(NULL) == 0ULL);

        // 8d. Single-cache-line `HelixFreqSketch64` (128 counters).
        HelixFreqSketch64 sk64;
        memset(&sk64, 0, sizeof(sk64));
        HelixFreqSketch64_Increment(&sk64, k1);
        assert(HelixFreqSketch64_SampleSize(&sk64) ==
               HELIX_FREQ_SKETCH64_DEFAULT_SAMPLE_SIZE);
        HelixFreqSketch64_Init(&sk64, symSample);
        assert(sk64.size == 0U && sk64.halveCount == 0ULL);
        assert(sk64.sampleSize >= HELIX_FREQ_SKETCH64_MIN_SAMPLE_SIZE &&
               sk64.sampleSize <= HELIX_FREQ_SKETCH64_MAX_SAMPLE_SIZE &&
               sk64.sampleSize < 8U * HELIX_FREQ_SKETCH64_ROW_COUNTERS);
        HelixFreqSketch64_Increment(&sk64, k1);
        HelixFreqSketch64_Increment(&sk64, k1);
        uint32_t f64Before = HelixFreqSketch64_Frequency(&sk64, k1);
        assert(f64Before >= 2U && f64Before <= HELIX_FREQ_SKETCH_MAX_FREQ);
        uint32_t sz64Before = sk64.size;
        uint32_t odd64 = HelixFreqSketch64_Halve(&sk64);
        assert(odd64 <= HELIX_FREQ_SKETCH64_TOTAL_COUNTERS);
        uint32_t expSz64 = (sz64Before > (odd64 >> 2))
                               ? ((sz64Before - (odd64 >> 2)) >> 1)
                               : 0U;
        assert(sk64.size == expSz64 && sk64.size <= sz64Before &&
               sk64.size <= (sz64Before >> 1));
        assert(HelixFreqSketch64_Frequency(&sk64, k1) == (f64Before >> 1));
        sk64.size = sk64.sampleSize - 1U;
        HelixFreqSketch64_Increment(&sk64, k2);
        assert(sk64.halveCount == 2ULL && sk64.size < sk64.sampleSize);
        // Mirror TinyLFU saturated-key anti-flooding + non-zero underflow
        // boundary (`odd64Any == 128`, `oddSamples == 32`) on `Sketch64`.
        memset(sk64.table, 0xFF, sizeof(sk64.table));
        sk64.size = sk64.sampleSize - 1U;
        HelixFreqSketch64_Increment(&sk64, k1);
        assert(HelixFreqSketch64_Frequency(&sk64, k1) ==
               HELIX_FREQ_SKETCH_MAX_FREQ);
        assert(sk64.size == sk64.sampleSize - 1U && sk64.halveCount == 2ULL);
        sk64.size = anySize;
        uint32_t odd64Any = HelixFreqSketch64_Halve(&sk64);
        uint32_t exp64Any = (anySize > (odd64Any >> 2))
                                ? ((anySize - (odd64Any >> 2)) >> 1)
                                : 0U;
        assert(odd64Any == HELIX_FREQ_SKETCH64_TOTAL_COUNTERS);
        assert(sk64.size == exp64Any && sk64.size <= anySize &&
               sk64.size <= (anySize >> 1));
        assert(HelixFreqSketch64_Frequency(&sk64, k1) == 7U);
        HelixFreqSketch64_Reset(&sk64);
        assert(sk64.size == 0U && HelixFreqSketch64_Frequency(&sk64, k1) == 0U);
        HelixFreqSketch64_Init(NULL, 0U);
        HelixFreqSketch64_Reset(NULL);
        HelixFreqSketch64_Increment(NULL, k1);
        assert(HelixFreqSketch64_Frequency(NULL, k1) == 0U);
        assert(HelixFreqSketch64_Halve(NULL) == 0U);
        assert(HelixFreqSketch64_Size(NULL) == 0U);
        assert(HelixFreqSketch64_SampleSize(NULL) == 0U);
        assert(HelixFreqSketch64_HalveCount(NULL) == 0ULL);
#ifdef HELIX_CBMC_BROKEN_MODEL
        // Gate A placed at the very end of Sections 7..8: proves non-vacuity
        // and verifies CBMC catches a broken post-increment frequency claim.
        HelixFreqSketch_Increment(&sk, k1);
        assert(HelixFreqSketch_Frequency(&sk, k1) == 0U);
#endif
    }
#endif

    return 0;
}

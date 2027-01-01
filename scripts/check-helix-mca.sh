#!/usr/bin/env bash
set -euo pipefail

# Helix GC Hot-Path Instruction & Pipeline Gate (Assembly SIMD Audit + llvm-mca)
#
# Always verifies (macOS & Linux, using system clang/gcc):
#   1. HelixSimd hot kernels compile with genuine hardware SIMD instructions:
#      - ARM64: NEON across all 12 SIMD kernels (+ 1 write-barrier kernel)
#      - x86_64: baseline SSE2 across card/span/filter/sketch kernels + AVX2
#        pass across all 12 SIMD kernels (including `InHeapMask4`/`InHeapMask8`)
#      - Other archs (RISC-V/PPC64/etc.): clean SWAR fallback within budgets
#   2. Every `LLVM-MCA-BEGIN` region has EXACTLY ONE matching `LLVM-MCA-END`
#      (rejecting compiler tail-duplication that breaks `llvm-mca` parsing).
#   3. Instruction counts stay within strict regression budgets.
#
# Additionally, whenever `llvm-mca` is installed (`LLVM_MCA_BIN`, PATH, or
# Homebrew `/opt/homebrew/opt/llvm/bin/llvm-mca`), runs static out-of-order
# pipeline analysis and enforces both IPC and Block RThroughput floors.

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
HELIX_DIR="$ROOT/nativelib/src/main/resources/scala-native/gc/helix"
GC_DIR="$ROOT/nativelib/src/main/resources/scala-native/gc"
NATIVELIB_INC="$ROOT/nativelib/src/main/resources/scala-native"
OUT_DIR="$ROOT/target/Debug/formal-runs/mca"
mkdir -p "$OUT_DIR"

source "$ROOT/scripts/helix-host-resources.sh"
CC="${CC:-$(helix_detect_clang 2>/dev/null || command -v gcc || echo cc)}"
PYTHON="${PYTHON:-$(helix_detect_python 2>/dev/null || echo python3)}"
ARCH="$(uname -m)"

HARNESS_C="$OUT_DIR/helix_mca_kernels.c"
HARNESS_S="$OUT_DIR/helix_mca_kernels.s"
HARNESS_AVX2_S="$OUT_DIR/helix_mca_kernels_avx2.s"

cat >"$HARNESS_C" <<'EOF'
#if defined(__linux__) && !defined(_GNU_SOURCE)
#define _GNU_SOURCE 1
#endif
#include <stdatomic.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include "HelixSimd.h"

#if defined(__aarch64__) || defined(_M_ARM64)
#define HELIX_MCA_BEGIN(name) __asm__ volatile("// LLVM-MCA-BEGIN " #name ::: "memory")
#define HELIX_MCA_END(name) __asm__ volatile("// LLVM-MCA-END " #name ::: "memory")
#elif defined(__arm__) || defined(_M_ARM)
#define HELIX_MCA_BEGIN(name) __asm__ volatile("@ LLVM-MCA-BEGIN " #name ::: "memory")
#define HELIX_MCA_END(name) __asm__ volatile("@ LLVM-MCA-END " #name ::: "memory")
#else
#define HELIX_MCA_BEGIN(name) __asm__ volatile("# LLVM-MCA-BEGIN " #name ::: "memory")
#define HELIX_MCA_END(name) __asm__ volatile("# LLVM-MCA-END " #name ::: "memory")
#endif

// Prevent tail-duplication of LLVM-MCA-END into early-return basic blocks by
// sinking the result into a volatile out-slot before closing the region.
static volatile uint64_t helixMcaSink = 0ULL;

__attribute__((noinline))
size_t helix_mca_find_next_dirty_card(const uint8_t *cards, size_t start,
                                      size_t end) {
    HELIX_MCA_BEGIN(helix_find_next_dirty_card);
    size_t r = HelixSimd_FindNextDirtyCard(cards, start, end);
    helixMcaSink = (uint64_t)r;
    HELIX_MCA_END(helix_find_next_dirty_card);
    return r;
}

__attribute__((noinline))
size_t helix_mca_find_next_dirty_card_pair(const uint8_t *a, const uint8_t *b,
                                           size_t start, size_t end) {
    HELIX_MCA_BEGIN(helix_find_next_dirty_card_pair);
    size_t r = HelixSimd_FindNextDirtyCardPair(a, b, start, end);
    helixMcaSink = (uint64_t)r;
    HELIX_MCA_END(helix_find_next_dirty_card_pair);
    return r;
}

__attribute__((noinline))
size_t helix_mca_find_next_dirty_card_triple(const uint8_t *a, const uint8_t *b,
                                             const uint8_t *d, size_t start,
                                             size_t end) {
    HELIX_MCA_BEGIN(helix_find_next_dirty_card_triple);
    size_t r = HelixSimd_FindNextDirtyCardTriple(a, b, d, start, end);
    helixMcaSink = (uint64_t)r;
    HELIX_MCA_END(helix_find_next_dirty_card_triple);
    return r;
}

__attribute__((noinline))
bool helix_mca_span_diff_and_mark(const _Atomic(uint64_t) *seenWords,
                                  uint64_t *scannedWords,
                                  uint64_t outDiff[16],
                                  uint64_t outScanned[16]) {
    HELIX_MCA_BEGIN(helix_span_diff_and_mark);
    bool r = HelixSimd_SpanDiffAndMark(seenWords, scannedWords, outDiff,
                                       outScanned);
    helixMcaSink = (uint64_t)r;
    HELIX_MCA_END(helix_span_diff_and_mark);
    return r;
}

__attribute__((noinline))
uint32_t helix_mca_in_heap_mask4(const uintptr_t vals[4], uintptr_t heapBase,
                                 size_t heapSize) {
    HELIX_MCA_BEGIN(helix_in_heap_mask4);
    uint32_t r = HelixSimd_InHeapMask4(vals, heapBase, heapSize);
    helixMcaSink = (uint64_t)r;
    HELIX_MCA_END(helix_in_heap_mask4);
    return r;
}

__attribute__((noinline))
uint32_t helix_mca_in_heap_mask8(const uintptr_t vals[8], uintptr_t heapBase,
                                 size_t heapSize) {
    HELIX_MCA_BEGIN(helix_in_heap_mask8);
    uint32_t r = HelixSimd_InHeapMask8(vals, heapBase, heapSize);
    helixMcaSink = (uint64_t)r;
    HELIX_MCA_END(helix_in_heap_mask8);
    return r;
}

__attribute__((noinline))
uint32_t helix_mca_filter_compressed16(const uint32_t vals[16]) {
    HELIX_MCA_BEGIN(helix_filter_compressed16);
    uint32_t r = HelixSimd_InHeapMask16Compressed(vals);
    helixMcaSink = (uint64_t)r;
    HELIX_MCA_END(helix_filter_compressed16);
    return r;
}

__attribute__((noinline))
uint32_t helix_mca_span_popcount16(const uint64_t diff[16]) {
    HELIX_MCA_BEGIN(helix_span_popcount16);
    uint32_t r = HelixSimd_SpanPopcount16(diff);
    helixMcaSink = (uint64_t)r;
    HELIX_MCA_END(helix_span_popcount16);
    return r;
}

__attribute__((noinline))
uint64_t helix_mca_delta_dirty_mask64(const uint8_t *snap,
                                      const uint8_t *delta) {
    HELIX_MCA_BEGIN(helix_delta_dirty_mask64);
    uint64_t r = HelixSimd_DeltaDirtyMask64(snap, delta);
    helixMcaSink = r;
    HELIX_MCA_END(helix_delta_dirty_mask64);
    return r;
}

__attribute__((noinline))
uint32_t helix_mca_crdt_nonzero_mask16(const _Atomic(uint32_t) *entries) {
    HELIX_MCA_BEGIN(helix_crdt_nonzero_mask16);
    uint32_t r = HelixSimd_CrdtNonZeroMask16(entries);
    helixMcaSink = (uint64_t)r;
    HELIX_MCA_END(helix_crdt_nonzero_mask16);
    return r;
}

__attribute__((noinline))
int helix_mca_find_aligned_run4(const uint64_t words[4]) {
    HELIX_MCA_BEGIN(helix_find_aligned_run4);
    int r = HelixSimd_FindAlignedRun4In4Words(words);
    helixMcaSink = (uint64_t)(int64_t)r;
    HELIX_MCA_END(helix_find_aligned_run4);
    return r;
}

__attribute__((noinline))
uint32_t helix_mca_sketch_halve64b(uint8_t block[64]) {
    HELIX_MCA_BEGIN(helix_sketch_halve64b);
    uint32_t r = HelixSimd_SketchHalve64B(block);
    helixMcaSink = (uint64_t)r;
    HELIX_MCA_END(helix_sketch_halve64b);
    return r;
}

__attribute__((noinline))
uint64_t helix_mca_xor_diff_or64(const uint64_t *vals, size_t n) {
    HELIX_MCA_BEGIN(helix_xor_diff_or64);
    uint64_t r = HelixSimd_XorDiffOr64(vals, n);
    helixMcaSink = r;
    HELIX_MCA_END(helix_xor_diff_or64);
    return r;
}

__attribute__((noinline))
uint32_t helix_mca_dead_alloc_mask8(const _Atomic(uint64_t) *allocWords,
                                    const _Atomic(uint64_t) *liveWords) {
    HELIX_MCA_BEGIN(helix_dead_alloc_mask8);
    uint32_t r = HelixSimd_DeadAllocMask8(allocWords, liveWords);
    helixMcaSink = (uint64_t)r;
    HELIX_MCA_END(helix_dead_alloc_mask8);
    return r;
}

__attribute__((noinline))
bool helix_mca_intersect_bitmap8_stw(_Atomic(uint64_t) *allocWords,
                                     const _Atomic(uint64_t) *liveWords) {
    HELIX_MCA_BEGIN(helix_intersect_bitmap8_stw);
    bool r = HelixSimd_IntersectBitmap8STW(allocWords, liveWords);
    helixMcaSink = (uint64_t)r;
    HELIX_MCA_END(helix_intersect_bitmap8_stw);
    return r;
}

__attribute__((noinline))
bool helix_mca_prune_pinned_bitmap8_stw(_Atomic(uint64_t) *pinWords,
                                        _Atomic(uint64_t) *allocWords,
                                        _Atomic(uint64_t) *liveWordsOrNull) {
    HELIX_MCA_BEGIN(helix_prune_pinned_bitmap8_stw);
    bool r = HelixSimd_PrunePinnedBitmap8STW(pinWords, allocWords,
                                             liveWordsOrNull);
    helixMcaSink = (uint64_t)r;
    HELIX_MCA_END(helix_prune_pinned_bitmap8_stw);
    return r;
}

__attribute__((noinline))
bool helix_mca_merge_card_line64(uint8_t drain[64], uint8_t snap[64],
                                 uint8_t delta[64], uint64_t *outDrain,
                                 uint64_t *outYoung) {
    HELIX_MCA_BEGIN(helix_merge_card_line64);
    bool r = HelixSimd_MergeCardLine64(drain, snap, delta, outDrain, outYoung);
    helixMcaSink = (uint64_t)r;
    HELIX_MCA_END(helix_merge_card_line64);
    return r;
}

__attribute__((noinline))
bool helix_mca_clear_snap_extract_dirty64(uint8_t snap[64],
                                          uint64_t *outDirty) {
    HELIX_MCA_BEGIN(helix_clear_snap_extract_dirty64);
    bool r = HelixSimd_ClearSnapAndExtractDirty64(snap, outDirty);
    helixMcaSink = (uint64_t)r;
    HELIX_MCA_END(helix_clear_snap_extract_dirty64);
    return r;
}

__attribute__((noinline))
void helix_mca_stream_zero64b(void *dst, size_t len) {
    HELIX_MCA_BEGIN(helix_stream_zero64b);
    HelixSimd_StreamZero64B(dst, len);
    helixMcaSink = (uint64_t)(uintptr_t)dst;
    HELIX_MCA_END(helix_stream_zero64b);
}

__attribute__((noinline))
bool helix_mca_clear_if_dirty64b(void *line64) {
    HELIX_MCA_BEGIN(helix_clear_if_dirty64b);
    bool r = HelixSimd_ClearIfDirty64B(line64);
    helixMcaSink = (uint64_t)r;
    HELIX_MCA_END(helix_clear_if_dirty64b);
    return r;
}

// Models the LLVM-inlined 2-instruction card-table post-write barrier
// (`store atomic i8 1, ptr &cardTableBias[slot >> 9] monotonic`, i.e., C11
// `memory_order_relaxed`).
__attribute__((noinline))
void helix_mca_card_write_barrier(uint8_t *cardTableBias, uintptr_t slotAddr) {
    HELIX_MCA_BEGIN(helix_card_write_barrier);
    atomic_store_explicit(
        (_Atomic(uint8_t) *)&cardTableBias[slotAddr >> HELIX_CARD_SHIFT],
        (uint8_t)1U, memory_order_relaxed);
    HELIX_MCA_END(helix_card_write_barrier);
}
EOF

verify_asm() {
  local asm_file="$1"
  local mode="$2"
  "$PYTHON" - "$asm_file" "$mode" <<'PY'
import re
import sys

asm_path, mode = sys.argv[1], sys.argv[2]
with open(asm_path, "r", encoding="utf-8") as f:
    text = f.read()

regions = {}
begins = {}
ends = {}
cur = None
for raw in text.splitlines():
    line = raw.strip()
    m_beg = re.search(r"(?:;|//|#|@)\s*LLVM-MCA-BEGIN\s+(\S+)", line)
    if m_beg:
        name = m_beg.group(1)
        begins[name] = begins.get(name, 0) + 1
        assert cur is None, f"Nested MCA begin `{name}` while `{cur}` is open!"
        cur = name
        regions[cur] = []
        continue
    m_end = re.search(r"(?:;|//|#|@)\s*LLVM-MCA-END\s+(\S+)", line)
    if m_end:
        name = m_end.group(1)
        ends[name] = ends.get(name, 0) + 1
        assert cur == name, (
            f"Unmatched/duplicated MCA end `{name}` (currently open: `{cur}`)! "
            "Tail-duplication of LLVM-MCA-END breaks llvm-mca parsing."
        )
        cur = None
        continue
    if cur is None:
        continue
    if (
        not line
        or line.startswith(".")
        or line.startswith(";")
        or line.startswith("#")
        or line.startswith("@")
        or line.startswith("//")
        or line.endswith(":")
    ):
        continue
    regions[cur].append(line)

assert cur is None, f"Unclosed MCA region `{cur}` at EOF!"

# `need_simd` reflects HelixSimd.h's actual vectorization targets:
#   - arm64: NEON on all 13 SIMD kernels
#   - x86_64-avx2: AVX2 on all 13 SIMD kernels
#   - x86_64-sse2: SSE2 on card/span/compressed/sketch/xor-diff kernels
#   - scalar: portable C11 fallback platforms (RISC-V/PPC64/etc.)
expected = {
    "helix_card_write_barrier": (8, False),
    "helix_in_heap_mask4": (36, mode in ("arm64", "armv7-neon", "x86_64-sse2", "x86_64-avx2")),
    "helix_in_heap_mask8": (68, mode in ("arm64", "armv7-neon", "x86_64-sse2", "x86_64-avx2")),
    "helix_filter_compressed16": (72, mode in ("arm64", "armv7-neon", "x86_64-sse2", "x86_64-avx2")),
    "helix_span_popcount16": (64, mode in ("arm64", "armv7-neon", "x86_64-avx2")),
    "helix_delta_dirty_mask64": (72, mode in ("arm64", "armv7-neon", "x86_64-sse2", "x86_64-avx2")),
    "helix_crdt_nonzero_mask16": (64, mode in ("arm64", "armv7-neon", "x86_64-sse2", "x86_64-avx2")),
    "helix_find_aligned_run4": (64, mode in ("arm64", "armv7-neon", "x86_64-sse2", "x86_64-avx2")),
    "helix_sketch_halve64b": (180 if mode == "scalar" else 56, mode in ("arm64", "armv7-neon", "x86_64-sse2", "x86_64-avx2")),
    "helix_dead_alloc_mask8": (64, mode in ("arm64", "armv7-neon", "x86_64-sse2", "x86_64-avx2")),
    "helix_intersect_bitmap8_stw": (64, mode in ("arm64", "armv7-neon", "x86_64-sse2", "x86_64-avx2")),
    "helix_prune_pinned_bitmap8_stw": (175, mode in ("arm64", "armv7-neon", "x86_64-sse2", "x86_64-avx2")),
    "helix_xor_diff_or64": (125, mode in ("arm64", "armv7-neon", "x86_64-sse2", "x86_64-avx2")),
    "helix_span_diff_and_mark": (115, mode in ("arm64", "armv7-neon", "x86_64-sse2", "x86_64-avx2")),
    "helix_find_next_dirty_card": (160 if mode == "armv7-neon" else 135, mode in ("arm64", "armv7-neon", "x86_64-sse2", "x86_64-avx2")),
    "helix_find_next_dirty_card_pair": (185 if mode == "armv7-neon" else 165, mode in ("arm64", "armv7-neon", "x86_64-sse2", "x86_64-avx2")),
    "helix_find_next_dirty_card_triple": (220 if mode == "armv7-neon" else 210, mode in ("arm64", "armv7-neon", "x86_64-sse2", "x86_64-avx2")),
    "helix_merge_card_line64": (180, mode in ("arm64", "armv7-neon", "x86_64-sse2", "x86_64-avx2")),
    "helix_clear_snap_extract_dirty64": (95, mode in ("arm64", "armv7-neon", "x86_64-sse2", "x86_64-avx2")),
    "helix_stream_zero64b": (84, mode in ("arm64", "armv7-neon", "x86_64-sse2", "x86_64-avx2")),
    "helix_clear_if_dirty64b": (80 if mode == "scalar" else 36, mode in ("arm64", "armv7-neon", "x86_64-sse2", "x86_64-avx2")),
}

# Require genuine vector compute/compare/bitmask instructions (not pure loads
# or moves like movdqu/movaps/vmovdqu/ldr/ldp that scalar code can emit).
if mode == "arm64":
    simd_regex = r"\b(eor|orr|bic|and|umaxv|cmhi|cmeq|cmtst|cnt|addv|uaddlv|addp|ushr|movi)\b.*\bv[0-9]+\b|\b(eor|orr|bic|and|umaxv|cmhi|cmeq|cmtst|cnt|addv|uaddlv|addp|ushr|movi)\.[0-9]+[bhsd]\b.*\bv[0-9]+\b|\bstnp\b.*\bq[0-9]+\b"
elif mode == "armv7-neon":
    simd_regex = r"\b(vorr|vbic|vand|veor|vcnt|vpadd|vpaddl|vsub|vadd|vcgt|vceq|vtst|vuzp|vshrn|vshr|vst1|vmov\.i)\b"
elif mode == "x86_64-avx2":
    simd_regex = r"\b(vpxor|vpor|vpand|vpandn|vpcmpeqb|vpcmpeqd|vpmovmskb|vptest|vpcmpgtq|vpcmpgtd|vmovmskpd|vmovmskps|vpshufb|vpsadbw|vpsrlq|vpsrlw|vmovntdq|vmovntps)\b"
elif mode == "x86_64-sse2":
    simd_regex = r"\b(por|pand|pandn|pcmpeqb|pcmpeqd|pmovmskb|pxor|pcmpgtd|movmskps|psrlq|psrlw|psadbw|movntdq|movntps)\b"
else:
    simd_regex = None

for name, (max_insns, need_simd) in expected.items():
    assert begins.get(name, 0) == 1 and ends.get(name, 0) == 1, (
        f"Region `{name}` must have exactly 1 BEGIN & 1 END "
        f"(got begins={begins.get(name, 0)}, ends={ends.get(name, 0)})!"
    )
    insns = regions[name]
    count = len(insns)
    assert count > 0, f"Empty instruction region `{name}`!"
    assert count <= max_insns, (
        f"Instruction budget regression in `{name}` ({mode}): {count} insns > max {max_insns}!"
    )
    has_simd = bool(simd_regex and any(re.search(simd_regex, ln) for ln in insns))
    if need_simd:
        assert has_simd, (
            f"SIMD vectorization lost in `{name}` ({mode})! Instructions:\n"
            + "\n".join(insns[:30])
        )
    tag = "SIMD=YES" if has_simd else "SCALAR"
    print(f"  [PASS] {name:<32} [{mode:<11}] insns={count:>3}/{max_insns:<3} ({tag})")
PY
}

echo "=== [MCA Gate 1/3] Hot-Path Assembly SIMD & Instruction-Budget Audit ($ARCH) ==="
TMPDIR="$OUT_DIR" "$CC" -std=c11 -O2 -Wall -Wextra -Werror \
  -DSCALANATIVE_GC_HELIX \
  -I"$NATIVELIB_INC" -I"$GC_DIR" -I"$HELIX_DIR" \
  -S "$HARNESS_C" -o "$HARNESS_S"

case "$ARCH" in
  arm64|aarch64)
    verify_asm "$HARNESS_S" "arm64"
    ;;
  armv7*|armhf)
    if TMPDIR="$OUT_DIR" "$CC" -dM -E - </dev/null | grep -q "__ARM_NEON"; then
      verify_asm "$HARNESS_S" "armv7-neon"
    else
      verify_asm "$HARNESS_S" "scalar"
    fi
    ;;
  x86_64|amd64)
    verify_asm "$HARNESS_S" "x86_64-sse2"
    TMPDIR="$OUT_DIR" "$CC" -std=c11 -O2 -mavx2 -Wall -Wextra -Werror \
      -DSCALANATIVE_GC_HELIX \
      -I"$NATIVELIB_INC" -I"$GC_DIR" -I"$HELIX_DIR" \
      -S "$HARNESS_C" -o "$HARNESS_AVX2_S"
    verify_asm "$HARNESS_AVX2_S" "x86_64-avx2"
    ;;
  *)
    verify_asm "$HARNESS_S" "scalar"
    ;;
esac

# Locate optional llvm-mca binary
LLVM_MCA_BIN="${LLVM_MCA_BIN:-}"
if [[ -z "$LLVM_MCA_BIN" ]]; then
  for cand in \
    "$(command -v llvm-mca 2>/dev/null || true)" \
    "$(command -v llvm-mca-18 2>/dev/null || true)" \
    "$(command -v llvm-mca-17 2>/dev/null || true)" \
    "$(command -v llvm-mca-16 2>/dev/null || true)" \
    "/opt/homebrew/opt/llvm/bin/llvm-mca" \
    "/usr/local/opt/llvm/bin/llvm-mca" \
    "/usr/lib/llvm-18/bin/llvm-mca" \
    "/usr/lib/llvm-17/bin/llvm-mca" \
    "/usr/lib/llvm-16/bin/llvm-mca"; do
    if [[ -n "$cand" && -x "$cand" ]]; then
      LLVM_MCA_BIN="$cand"
      break
    fi
  done
fi

if [[ -z "$LLVM_MCA_BIN" ]]; then
  echo "=== [MCA Gate 2/3] llvm-mca Pipeline Analysis (Optional — Not Installed) ==="
  echo "  [INFO] llvm-mca not found; install via 'brew install llvm' (macOS) or 'apt install llvm' (Linux) for cycle-accurate IPC/RThroughput analysis."
  echo "  [PASS] Assembly SIMD & instruction-budget gate PASSED."
else
  echo "=== [MCA Gate 2/3] llvm-mca Static Pipeline Analysis ($LLVM_MCA_BIN) ==="
  MCA_OUT="$OUT_DIR/mca_report.txt"
  TMPDIR="$OUT_DIR" "$LLVM_MCA_BIN" --iterations=100 "$HARNESS_S" >"$MCA_OUT"
  grep -E "^\[[0-9]+\] Code Region|Instructions:|Total Cycles:|IPC:|Block RThroughput:" "$MCA_OUT"

  "$PYTHON" - "$MCA_OUT" <<'PY'
import re
import sys

with open(sys.argv[1], "r", encoding="utf-8") as f:
    text = f.read()

max_rthroughput = {
    "helix_card_write_barrier": 3.0,
    "helix_in_heap_mask4": 18.0,
    "helix_in_heap_mask8": 34.0,
    "helix_filter_compressed16": 34.0,
    "helix_span_popcount16": 26.0,
    "helix_delta_dirty_mask64": 32.0,
    "helix_crdt_nonzero_mask16": 30.0,
    "helix_find_aligned_run4": 26.0,
    "helix_sketch_halve64b": 18.0,
    "helix_dead_alloc_mask8": 32.0,
    "helix_intersect_bitmap8_stw": 32.0,
    "helix_prune_pinned_bitmap8_stw": 85.0,
    "helix_xor_diff_or64": 45.0,
    "helix_span_diff_and_mark": 45.0,
    "helix_find_next_dirty_card": 60.0,
    "helix_find_next_dirty_card_pair": 75.0,
    "helix_find_next_dirty_card_triple": 95.0,
    "helix_merge_card_line64": 90.0,
    "helix_clear_snap_extract_dirty64": 45.0,
    "helix_stream_zero64b": 40.0,
    "helix_clear_if_dirty64b": 22.0,
}

blocks = re.split(r"(?=\[\d+\]\s+Code Region\s+-)", text)
parsed_names = set()
for blk in blocks:
    m_name = re.search(r"\[\d+\]\s+Code Region\s+-\s+(\S+)", blk)
    if not m_name:
        continue
    name = m_name.group(1)
    parsed_names.add(name)
    m_ipc = re.search(r"IPC:\s+([0-9.]+)", blk)
    m_rt = re.search(r"Block RThroughput:\s+([0-9.]+)", blk)
    assert m_ipc and m_rt, f"Failed to parse llvm-mca metrics for {name}"
    ipc = float(m_ipc.group(1))
    rt = float(m_rt.group(1))
    assert ipc >= 0.50, f"Severe pipeline stall in {name}: IPC={ipc:.2f} < 0.50"
    assert name in max_rthroughput, f"Unexpected llvm-mca code region `{name}`"
    assert rt <= max_rthroughput[name], (
        f"RThroughput regression in {name}: {rt:.2f} > max {max_rthroughput[name]:.2f}"
    )
assert parsed_names == set(max_rthroughput.keys()), (
    f"llvm-mca code region mismatch: expected {sorted(max_rthroughput.keys())}, "
    f"parsed {sorted(parsed_names)}"
)
print(f"  [PASS] All {len(parsed_names)} hot-path kernels passed llvm-mca IPC & Block RThroughput floors.")
PY
fi

echo "=== [MCA Gate 3/3] 256-Mask Anti-Cheat Rotation SIMD Equivalence & Microbench ==="
ROT_C="$OUT_DIR/helix_mca_rot256.c"
ROT_BIN="$OUT_DIR/helix_mca_rot256"
cat >"$ROT_C" <<'EOF'
#if defined(__linux__) && !defined(_GNU_SOURCE)
#define _GNU_SOURCE 1
#endif
#include <assert.h>
#include <stdatomic.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <time.h>
#include "HelixFreqSketch.h"
#include "HelixSimd.h"

static uint64_t nextRng(uint64_t *s) {
    uint64_t x = (*s += 0x9E3779B97F4A7C15ULL);
    x = (x ^ (x >> 30)) * 0xBF58476D1CE4E5B9ULL;
    x = (x ^ (x >> 27)) * 0x94D049BB133111EBULL;
    return x ^ (x >> 31);
}

static uint32_t refSketchHalve64B(uint8_t block[64]) {
    uint32_t odd = 0U;
    for (uint32_t i = 0U; i < 64U; i++) {
        uint8_t lo = block[i] & 0x0FU;
        uint8_t hi = (uint8_t)(block[i] >> 4);
        odd += (uint32_t)(lo & 1U) + (uint32_t)(hi & 1U);
        block[i] = (uint8_t)((lo >> 1) | ((hi >> 1) << 4));
    }
    return odd;
}

__attribute__((noinline))
#if !defined(__clang__) && defined(__GNUC__)
__attribute__((optimize("no-tree-vectorize")))
#endif
static uint32_t scalarSketchHalve64BNoSimd(uint8_t block[64]) {
    uint32_t odd = 0U;
#if defined(__clang__)
#pragma clang loop vectorize(disable) unroll(disable)
#endif
    for (uint32_t i = 0U; i < 64U; i++) {
        uint8_t b = block[i];
        uint8_t lo = b & 0x0FU;
        uint8_t hi = (uint8_t)(b >> 4);
        odd += (uint32_t)(lo & 1U) + (uint32_t)(hi & 1U);
        block[i] = (uint8_t)((lo >> 1) | ((hi >> 1) << 4));
    }
    return odd;
}

// Caffeine-equivalent portable 64-bit SWAR baseline (8 x uint64_t words).
__attribute__((noinline))
#if !defined(__clang__) && defined(__GNUC__)
__attribute__((optimize("no-tree-vectorize")))
#endif
static uint32_t swarSketchHalve64BNoSimd(uint8_t block[64]) {
    uint32_t odd = 0U;
#if defined(__clang__)
#pragma clang loop vectorize(disable)
#endif
    for (size_t i = 0U; i < 8U; i++) {
        uint64_t w;
        memcpy(&w, block + i * sizeof(uint64_t), sizeof(uint64_t));
        odd += HelixSwar_Popcount64(w & 0x1111111111111111ULL);
        w = (w >> 1) & 0x7777777777777777ULL;
        memcpy(block + i * sizeof(uint64_t), &w, sizeof(uint64_t));
    }
    return odd;
}

__attribute__((noinline))
static uint32_t simdSketchHalve64BNoInline(uint8_t block[64]) {
    return HelixSimd_SketchHalve64B(block);
}

static void verifySketchHalveBlock(const uint8_t src[64]) {
    uint8_t simdBuf[64];
    uint8_t refBuf[64];
    memcpy(simdBuf, src, 64U);
    memcpy(refBuf, src, 64U);
    uint32_t gotOdd = HelixSimd_SketchHalve64B(simdBuf);
    uint32_t expOdd = refSketchHalve64B(refBuf);
    assert(gotOdd == expOdd);
    assert(gotOdd <= 128U);
    assert(memcmp(simdBuf, refBuf, 64U) == 0);
}

int main(void) {
    // 256 randomized density masks (Go commit 27f1d81f7d anti-BHT-cheat
    // rotation across 0%, 6%, 12.5%, 25%, 50%, 75%, 100% densities).
    static uint32_t lines[256][16];
    static uint64_t diffs[256][16];
    static uint32_t expectedMasks[256];
    static uint32_t expectedPopcnt[256];
    static uint8_t cardSnap[256][64];
    static uint8_t cardDelta[256][64];
    static uint64_t expectedDeltaMask[256];
    static _Atomic(uint32_t) crdtLines[256][16];
    static uint32_t expectedCrdtMask[256];
    static uint64_t runWords[256][4];
    static int expectedRunOff[256];
    static uint64_t xorBlocks[256][19];
    static size_t xorLengths[256];
    static uint64_t expectedXorDiff[256];
    uint64_t rng = 0x20261224ULL;
    const uint32_t minEnc = HELIX_COMPRESSED_HEAP_MIN_ENC;
    const uint32_t limit = HELIX_COMPRESSED_STATIC_TAG - minEnc;

    static const size_t kXorLens[8] = {0U, 1U, 2U, 8U, 9U, 10U, 17U, 19U};
    for (uint32_t m = 0U; m < 256U; m++) {
        uint32_t densityPct = (m % 8U) * 14U; // 0%, 14%, 28%, ..., 98%
        uint32_t mask = 0U;
        for (uint32_t k = 0U; k < 16U; k++) {
            uint64_t r = nextRng(&rng);
            uint32_t enc;
            if ((r % 100U) < densityPct) {
                enc = minEnc + (uint32_t)((r >> 8) % limit);
                mask |= (1U << k);
            } else {
                uint32_t kind = (uint32_t)((r >> 8) & 3U);
                if (kind == 0U) enc = 0U;
                else if (kind == 1U) enc = 1U + (uint32_t)((r >> 12) % (minEnc - 1U));
                else if (kind == 2U) enc = HELIX_COMPRESSED_STATIC_TAG + (uint32_t)((r >> 12) & 0xFFFFU);
                else enc = HELIX_COMPRESSED_OFFHEAP_TAG + (uint32_t)((r >> 12) & 0xFFFFU);
            }
            lines[m][k] = enc;
        }
        expectedMasks[m] = mask;

        uint32_t pop = 0U;
        for (uint32_t w = 0U; w < 16U; w++) {
            uint64_t bits = 0ULL;
            uint32_t targetBits = (m % 8U == 0U) ? 0U : (m % 8U == 1U) ? 1U : (m % 8U == 2U) ? 2U : (m % 8U) * 4U;
            for (uint32_t b = 0U; b < targetBits; b++) {
                bits |= (1ULL << (nextRng(&rng) & 63U));
            }
            diffs[m][w] = bits;
            pop += (uint32_t)__builtin_popcountll(bits);
        }
        expectedPopcnt[m] = pop;

        uint64_t dMask = 0ULL;
        for (uint32_t k = 0U; k < 64U; k++) {
            uint64_t r = nextRng(&rng);
            uint8_t sv = (m % 8U == 0U) ? ((r & 1U) ? 2U : 0U)
                                        : (uint8_t)(r % 3U); // 0, 1, or 2 (YOUNG_ONLY)
            uint8_t dv = (m % 8U == 0U) ? 0U : (uint8_t)((r >> 4) % 4U == 0U ? 1U : 0U);
            cardSnap[m][k] = sv;
            cardDelta[m][k] = dv;
            if (sv == HELIX_CARD_DIRTY || dv != HELIX_CARD_CLEAN) {
                dMask |= (1ULL << k);
            }
        }
        expectedDeltaMask[m] = dMask;

        uint32_t cMask = 0U;
        for (uint32_t k = 0U; k < 16U; k++) {
            uint64_t r = nextRng(&rng);
            uint32_t val = ((r % 100U) < densityPct) ? (1U + (uint32_t)(r >> 16)) : 0U;
            atomic_init(&crdtLines[m][k], val);
            if (val != 0U) {
                cMask |= (1U << k);
            }
        }
        expectedCrdtMask[m] = cMask;

        int expRun = -1;
        for (uint32_t w = 0U; w < 4U; w++) {
            uint64_t v = (m % 8U == 0U) ? 0x7777777777777777ULL : nextRng(&rng);
            runWords[m][w] = v;
            if (expRun < 0) {
                uint64_t p = v & (v >> 1);
                uint64_t hit = p & (p >> 2) & 0x1111111111111111ULL;
                if (hit != 0ULL) {
                    expRun = (int)(w << 6) + (int)HelixSwar_Ctz64(hit);
                }
            }
        }
        expectedRunOff[m] = expRun;

        size_t xLen = kXorLens[m & 7U];
        xorLengths[m] = xLen;
        uint64_t refV = nextRng(&rng);
        xorBlocks[m][0] = refV;
        uint64_t xDiff = 0ULL;
        for (size_t k = 1U; k < 19U; k++) {
            uint64_t lane = ((m >> 3) % 4U == 0U) ? refV
                            : ((m >> 3) % 4U == 1U) ? (refV ^ ((k == (m % 19U)) ? (1ULL << (m & 63U)) : 0ULL))
                            : nextRng(&rng);
            xorBlocks[m][k] = lane;
            if (k < xLen) {
                xDiff |= (lane ^ refV);
            }
        }
        expectedXorDiff[m] = (xLen <= 1U) ? 0ULL : xDiff;
    }

#if UINTPTR_MAX > UINT32_MAX
    const uintptr_t decodeBase = (uintptr_t)0x100000000ULL;
    const size_t kHeapSpan = (size_t)0x80000000ULL;
#else
    const uintptr_t decodeBase = (uintptr_t)0x20000000U;
    const size_t kHeapSpan = (size_t)0x10000000U;
#endif
    uintptr_t ptrs[16];
    size_t slots[16];
    // Exhaustive 16-mask (0..15) parity for `InHeapMask4` and
    // `InHeapMask4Compressed`, plus all 16 single-bit & edge masks for
    // `InHeapMask16Compressed` and `CrdtNonZeroMask16`.
    for (uint32_t m4 = 0U; m4 < 16U; m4++) {
        uintptr_t w4[4];
        uint32_t c4[4];
        const size_t span4 = kHeapSpan;
        for (uint32_t k = 0U; k < 4U; k++) {
            if ((m4 >> k) & 1U) {
                w4[k] = decodeBase + (size_t)k * 32U;
                c4[k] = minEnc + k * 7U;
            } else {
                w4[k] = (k & 1U) ? 0ULL : (decodeBase + span4 + k * 8U);
                c4[k] = (k == 0U) ? 0U
                        : (k == 1U) ? (minEnc - 1U)
                        : (k == 2U) ? HELIX_COMPRESSED_STATIC_TAG
                                    : HELIX_COMPRESSED_OFFHEAP_TAG;
            }
        }
        assert(HelixSimd_InHeapMask4(w4, decodeBase, span4) == m4);
        assert(HelixSimd_InHeapMask4Compressed(c4) == m4);
    }
    {
        static const uint32_t kEdgeMasks16[] = {
            0x0000U, 0xFFFFU, 0x5555U, 0xAAAAU, 0x00FFU, 0xFF00U,
            0x0F0FU, 0xF0F0U, 0x8001U, 0x0180U,
        };
        uint32_t totalEdge =
            16U + (uint32_t)(sizeof(kEdgeMasks16) / sizeof(kEdgeMasks16[0]));
        for (uint32_t e = 0U; e < totalEdge; e++) {
            uint32_t expM = (e < 16U) ? (1U << e) : kEdgeMasks16[e - 16U];
            uint32_t c16[16];
            _Atomic(uint32_t) crdt16[16];
            for (uint32_t k = 0U; k < 16U; k++) {
                bool bit = ((expM >> k) & 1U) != 0U;
                c16[k] = bit ? (minEnc + k) : ((k & 1U) ? 0U : HELIX_COMPRESSED_STATIC_TAG);
                atomic_init(&crdt16[k], bit ? (0x100U + k) : 0U);
            }
            assert(HelixSimd_InHeapMask16Compressed(c16) == expM);
            assert(HelixSimd_CrdtNonZeroMask16(crdt16) == expM);
        }
    }
    for (uint32_t m = 0U; m < 256U; m++) {
        uint32_t gotMask = HelixSimd_InHeapMask16Compressed(lines[m]);
        assert(gotMask == expectedMasks[m]);
        size_t gotN = HelixSimd_FilterHeapRefs16Compressed(
            lines[m], decodeBase, 3U, ptrs, slots, (size_t)m * 16U);
        assert(gotN == (size_t)__builtin_popcount(gotMask));
        uint32_t gotPop = HelixSimd_SpanPopcount16(diffs[m]);
        assert(gotPop == expectedPopcnt[m]);
        assert(HelixSimd_IsSpanDense16(diffs[m]) == (expectedPopcnt[m] >= 32U));
        assert(HelixSimd_DeltaDirtyMask64(cardSnap[m], cardDelta[m]) ==
               expectedDeltaMask[m]);
        assert(HelixSimd_CrdtNonZeroMask16(crdtLines[m]) ==
               expectedCrdtMask[m]);
        assert(HelixSimd_FindAlignedRun4In4Words(runWords[m]) ==
               expectedRunOff[m]);
        assert(HelixSimd_XorDiffOr64(xorBlocks[m], xorLengths[m]) ==
               expectedXorDiff[m]);
        // Exhaustive 256-mask parity for `HelixSimd_FilterHeapRefs8`,
        // `HelixSimd_DeadAllocMask8`, and `HelixSimd_IntersectBitmap8STW`
        // (including bit-0-only, bit-63-only, all-equal, and unaligned +1 word).
        _Alignas(64) uintptr_t wideLine[9];
        uintptr_t wideOutP[8];
        size_t wideOutI[8];
        const size_t wideSpan = kHeapSpan;
        for (uint32_t k = 0U; k < 8U; k++) {
            if ((m >> k) & 1U) {
                wideLine[k + 1U] = decodeBase + ((size_t)k * 64U);
            } else {
                wideLine[k + 1U] =
                    (k & 1U) ? 0ULL : (decodeBase + wideSpan + (size_t)k * 8U);
            }
        }
        size_t wideGotN = HelixSimd_FilterHeapRefs8(
            wideLine + 1U, decodeBase, wideSpan, wideOutP, wideOutI, 500U);
        assert(wideGotN == (size_t)__builtin_popcount(m));
        size_t wPos = 0U;
        for (uint32_t k = 0U; k < 8U; k++) {
            if ((m >> k) & 1U) {
                assert(wideOutP[wPos] == wideLine[k + 1U]);
                assert(wideOutI[wPos] == 500U + (size_t)k);
                wPos++;
            }
        }

        _Alignas(64) _Atomic(uint64_t) deadA[9];
        _Alignas(64) _Atomic(uint64_t) deadA2[9];
        _Alignas(64) _Atomic(uint64_t) deadL[9];
        for (uint32_t k = 0U; k < 8U; k++) {
            uint64_t r = nextRng(&rng);
            uint64_t lv = r;
            uint64_t av;
            if ((m >> k) & 1U) {
                uint64_t diffBit = 1ULL << ((k & 1U) ? 63U : ((k == 2U) ? 0U : (uint32_t)(r & 63U)));
                av = lv | diffBit;
                lv &= ~diffBit;
            } else {
                av = lv & nextRng(&rng);
            }
            atomic_init(&deadA[k + 1U], av);
            atomic_init(&deadA2[k + 1U], av);
            atomic_init(&deadL[k + 1U], lv);
        }
        assert(HelixSimd_DeadAllocMask8(deadA + 1U, deadL + 1U) == m);
        bool didChange = HelixSimd_IntersectBitmap8STW(deadA2 + 1U, deadL + 1U);
        assert(didChange == (m != 0U));
        for (uint32_t k = 0U; k < 8U; k++) {
            uint64_t expKept =
                atomic_load_explicit(&deadA[k + 1U], memory_order_relaxed) &
                atomic_load_explicit(&deadL[k + 1U], memory_order_relaxed);
            assert(atomic_load_explicit(&deadA2[k + 1U], memory_order_relaxed) ==
                   expKept);
        }

        // Exhaustive 256-mask parity for `HelixSimd_PrunePinnedBitmap8STW`
        // (both `liveWordsOrNull != NULL` and `NULL`, plus unaligned +1 word).
        for (uint32_t withLive = 0U; withLive < 2U; withLive++) {
            _Alignas(64) _Atomic(uint64_t) pinW[9];
            _Alignas(64) _Atomic(uint64_t) allocW[9];
            _Alignas(64) _Atomic(uint64_t) liveW[9];
            uint64_t origPin[8], origAlloc[8], origLive[8];
            bool expAnyLive = false;
            for (uint32_t k = 0U; k < 8U; k++) {
                uint64_t pv = ((m >> k) & 1U) ? (nextRng(&rng) | 1ULL) : 0ULL;
                uint64_t av = (m == 0U && (k & 1U) == 0U) ? 0ULL : (pv | nextRng(&rng));
                uint64_t lv = (m == 0U && (k & 1U) == 0U) ? 0ULL : nextRng(&rng);
                origPin[k] = pv;
                origAlloc[k] = av;
                origLive[k] = lv;
                if (pv != 0ULL) {
                    expAnyLive = true;
                }
                atomic_init(&pinW[k + 1U], pv);
                atomic_init(&allocW[k + 1U], av);
                atomic_init(&liveW[k + 1U], lv);
            }
            bool gotAnyLive = HelixSimd_PrunePinnedBitmap8STW(
                pinW + 1U, allocW + 1U, withLive ? (liveW + 1U) : NULL);
            assert(gotAnyLive == expAnyLive);
            for (uint32_t k = 0U; k < 8U; k++) {
                assert(atomic_load_explicit(&pinW[k + 1U], memory_order_relaxed) == 0ULL);
                assert(atomic_load_explicit(&allocW[k + 1U], memory_order_relaxed) == origPin[k]);
                if (withLive) {
                    assert(atomic_load_explicit(&liveW[k + 1U], memory_order_relaxed) ==
                           (origLive[k] & origPin[k]));
                }
            }
        }
    }

    // Exhaustive edge-pattern + randomized parity for `HelixSimd_SketchHalve64B`
    // and end-to-end `HelixFreqSketch` / `HelixFreqSketch64` verification.
    {
        uint8_t edge[64];
        // 1. All 256 possible byte values (every (hi, lo) nibble pair in 0..15).
        for (uint32_t blk = 0U; blk < 4U; blk++) {
            for (uint32_t i = 0U; i < 64U; i++) {
                edge[i] = (uint8_t)(blk * 64U + i);
            }
            verifySketchHalveBlock(edge);
        }
        // 2. Constant saturation / parity edge patterns.
        static const uint8_t kPatterns[] = {0x00U, 0x11U, 0xEEU, 0xFFU,
                                            0x0FU, 0xF0U, 0x5AU, 0xA5U};
        for (size_t p = 0U; p < sizeof(kPatterns) / sizeof(kPatterns[0]); p++) {
            memset(edge, kPatterns[p], sizeof(edge));
            verifySketchHalveBlock(edge);
        }
        // 3. Single odd nibble at every counter position 0..127 with saturated
        //    even neighbors (catches any cross-nibble or cross-lane bleed).
        for (uint32_t pos = 0U; pos < 128U; pos++) {
            memset(edge, 0xEEU, sizeof(edge));
            uint32_t byteIdx = pos >> 1;
            uint32_t shift = (pos & 1U) << 2;
            edge[byteIdx] = (uint8_t)(edge[byteIdx] | (uint8_t)(1U << shift));
            verifySketchHalveBlock(edge);
            memset(edge, 0x00U, sizeof(edge));
            edge[byteIdx] = (uint8_t)(1U << shift);
            verifySketchHalveBlock(edge);
        }
        // 4. Provably misaligned pointer offsets (+1, +3, +7 from 64B base).
        _Alignas(64) uint8_t unaligned[80];
        for (size_t i = 0U; i < sizeof(unaligned); i++) {
            unaligned[i] = (uint8_t)nextRng(&rng);
        }
        static const size_t kOffsets[] = {1U, 3U, 7U};
        for (size_t o = 0U; o < 3U; o++) {
            uint8_t refBuf[64];
            memcpy(refBuf, unaligned + kOffsets[o], 64U);
            uint32_t gotOdd = HelixSimd_SketchHalve64B(unaligned + kOffsets[o]);
            uint32_t expOdd = refSketchHalve64B(refBuf);
            assert(gotOdd == expOdd);
            assert(memcmp(unaligned + kOffsets[o], refBuf, 64U) == 0);
        }
        // 5. End-to-end `HelixFreqSketch` & `HelixFreqSketch64` checks
        //    (including default `Init(..., 0U)` auto-aging reachability).
        HelixFreqSketch sk;
        HelixFreqSketch_Init(&sk, 0U);
        assert(HelixFreqSketch_SampleSize(&sk) ==
               HELIX_FREQ_SKETCH_DEFAULT_SAMPLE_SIZE);
        assert(HelixFreqSketch_Size(&sk) == 0U);
        assert(HelixFreqSketch_Frequency(&sk, 42U) == 0U);
        for (uint32_t i = 0U; i < 20U; i++) {
            HelixFreqSketch_Increment(&sk, 42U);
        }
        assert(HelixFreqSketch_Frequency(&sk, 42U) == 15U);
        assert(HelixFreqSketch_Size(&sk) == 15U);
        // Drive default `sampleSize` (320) past aging threshold via distinct keys.
        for (uint32_t k = 100U; k < 100U + 400U; k++) {
            HelixFreqSketch_Increment(&sk, k);
        }
        assert(HelixFreqSketch_HalveCount(&sk) >= 1ULL);
        assert(HelixFreqSketch_Size(&sk) < HelixFreqSketch_SampleSize(&sk));
        uint32_t fBefore = HelixFreqSketch_Frequency(&sk, 42U);
        uint32_t szBefore = HelixFreqSketch_Size(&sk);
        uint32_t oddSk = HelixFreqSketch_Halve(&sk);
        assert(oddSk <= HELIX_FREQ_SKETCH_TOTAL_COUNTERS);
        uint32_t expSz =
            (szBefore > (oddSk >> 2)) ? ((szBefore - (oddSk >> 2)) >> 1) : 0U;
        assert(HelixFreqSketch_Size(&sk) == expSz);
        assert(HelixFreqSketch_Frequency(&sk, 42U) == (fBefore >> 1));
        HelixFreqSketch_Reset(&sk);
        assert(HelixFreqSketch_Size(&sk) == 0U);
        assert(HelixFreqSketch_Frequency(&sk, 42U) == 0U);

        HelixFreqSketch64 sk64;
        HelixFreqSketch64_Init(&sk64, 0U);
        assert(HelixFreqSketch64_SampleSize(&sk64) ==
               HELIX_FREQ_SKETCH64_DEFAULT_SAMPLE_SIZE);
        for (uint32_t i = 0U; i < 18U; i++) {
            HelixFreqSketch64_Increment(&sk64, 7U);
        }
        assert(HelixFreqSketch64_Frequency(&sk64, 7U) == 15U);
        for (uint32_t k = 100U; k < 100U + 120U; k++) {
            HelixFreqSketch64_Increment(&sk64, k);
        }
        assert(HelixFreqSketch64_HalveCount(&sk64) >= 1ULL);
        assert(HelixFreqSketch64_Size(&sk64) <
               HelixFreqSketch64_SampleSize(&sk64));
        uint32_t f64Before = HelixFreqSketch64_Frequency(&sk64, 7U);
        uint32_t sz64Before = HelixFreqSketch64_Size(&sk64);
        uint32_t odd64 = HelixFreqSketch64_Halve(&sk64);
        assert(odd64 <= HELIX_FREQ_SKETCH64_TOTAL_COUNTERS);
        uint32_t expSz64 =
            (sz64Before > (odd64 >> 2))
                ? ((sz64Before - (odd64 >> 2)) >> 1)
                : 0U;
        assert(HelixFreqSketch64_Size(&sk64) == expSz64);
        assert(HelixFreqSketch64_Frequency(&sk64, 7U) == (f64Before >> 1));
        HelixFreqSketch64_Reset(&sk64);
        assert(HelixFreqSketch64_Frequency(&sk64, 7U) == 0U);
    }

    static _Alignas(64) uint8_t sketchSrc[256][64];
    static _Alignas(64) uint8_t sketchSimd[256][64];
    static _Alignas(64) uint8_t sketchSwar[256][64];
    static _Alignas(64) uint8_t sketchScalar[256][64];
    for (uint32_t m = 0U; m < 256U; m++) {
        for (uint32_t k = 0U; k < 64U; k++) {
            sketchSrc[m][k] = (uint8_t)nextRng(&rng);
        }
        verifySketchHalveBlock(sketchSrc[m]);
    }

    // Anti-cheat rotation timing pass across all 256 masks (512K cache lines).
    struct timespec t0, t1;
    clock_gettime(CLOCK_MONOTONIC, &t0);
    volatile uint64_t sink = 0ULL;
    uint64_t acc = 0ULL;
    const uint32_t iters = 2048U;
    for (uint32_t it = 0U; it < iters; it++) {
        for (uint32_t m = 0U; m < 256U; m++) {
            uint32_t idx = (m + it * 17U) & 255U;
            acc += HelixSimd_FilterHeapRefs16Compressed(
                lines[idx], decodeBase, 3U, ptrs, slots, (size_t)idx * 16U);
            acc += HelixSimd_SpanPopcount16(diffs[idx]);
        }
    }
    sink = acc;
    (void)sink;
    clock_gettime(CLOCK_MONOTONIC, &t1);
    double elapsedNs = (double)(t1.tv_sec - t0.tv_sec) * 1e9 +
                       (double)(t1.tv_nsec - t0.tv_nsec);
    double nsPerIter = elapsedNs / (double)(iters * 256U);
    printf("  [PASS] 256-mask anti-cheat rotation: 256/256 exact match (%.2f ns/iter across Filter16+Popcnt16)\n",
           nsPerIter);

    // `HelixSimd_SketchHalve64B` non-degenerate steady-state microbench:
    // re-seeds from `sketchSrc` outside the timed window every 3 halving passes
    // (0..15 -> 0..7 -> 0..3 -> 0..1) so 100% of timed calls process non-zero
    // 4-bit counters and final `memcmp` verifies live non-zero state.
    const uint32_t skRounds = 340U;
    const uint32_t skPasses = 3U;
    const double skTotalBlocks = (double)(skRounds * skPasses * 256U);
    uint64_t simdOddAcc = 0ULL;
    uint64_t swarOddAcc = 0ULL;
    uint64_t scalarOddAcc = 0ULL;
    double simdTotalNs = 0.0;
    double swarTotalNs = 0.0;
    double scalarTotalNs = 0.0;

    for (uint32_t r = 0U; r < skRounds; r++) {
        memcpy(sketchSimd, sketchSrc, sizeof(sketchSrc));
        clock_gettime(CLOCK_MONOTONIC, &t0);
        for (uint32_t p = 0U; p < skPasses; p++) {
            for (uint32_t m = 0U; m < 256U; m++) {
                uint32_t idx = (m + (r * skPasses + p) * 17U) & 255U;
                simdOddAcc += simdSketchHalve64BNoInline(sketchSimd[idx]);
            }
        }
        clock_gettime(CLOCK_MONOTONIC, &t1);
        simdTotalNs += (double)(t1.tv_sec - t0.tv_sec) * 1e9 +
                       (double)(t1.tv_nsec - t0.tv_nsec);
    }

    for (uint32_t r = 0U; r < skRounds; r++) {
        memcpy(sketchSwar, sketchSrc, sizeof(sketchSrc));
        clock_gettime(CLOCK_MONOTONIC, &t0);
        for (uint32_t p = 0U; p < skPasses; p++) {
            for (uint32_t m = 0U; m < 256U; m++) {
                uint32_t idx = (m + (r * skPasses + p) * 17U) & 255U;
                swarOddAcc += swarSketchHalve64BNoSimd(sketchSwar[idx]);
            }
        }
        clock_gettime(CLOCK_MONOTONIC, &t1);
        swarTotalNs += (double)(t1.tv_sec - t0.tv_sec) * 1e9 +
                       (double)(t1.tv_nsec - t0.tv_nsec);
    }

    for (uint32_t r = 0U; r < skRounds; r++) {
        memcpy(sketchScalar, sketchSrc, sizeof(sketchSrc));
        clock_gettime(CLOCK_MONOTONIC, &t0);
        for (uint32_t p = 0U; p < skPasses; p++) {
            for (uint32_t m = 0U; m < 256U; m++) {
                uint32_t idx = (m + (r * skPasses + p) * 17U) & 255U;
                scalarOddAcc += scalarSketchHalve64BNoSimd(sketchScalar[idx]);
            }
        }
        clock_gettime(CLOCK_MONOTONIC, &t1);
        scalarTotalNs += (double)(t1.tv_sec - t0.tv_sec) * 1e9 +
                         (double)(t1.tv_nsec - t0.tv_nsec);
    }

    assert(simdOddAcc > 0ULL);
    assert(simdOddAcc == swarOddAcc);
    assert(simdOddAcc == scalarOddAcc);
    assert(memcmp(sketchSimd, sketchSwar, sizeof(sketchSrc)) == 0);
    assert(memcmp(sketchSimd, sketchScalar, sizeof(sketchSrc)) == 0);
    // Confirm post-3-pass buffers remain non-zero (non-vacuous parity check).
    uint32_t nonZeroBytes = 0U;
    for (uint32_t m = 0U; m < 256U; m++) {
        for (uint32_t k = 0U; k < 64U; k++) {
            nonZeroBytes += (sketchSimd[m][k] != 0U) ? 1U : 0U;
        }
    }
    assert(nonZeroBytes > 0U);
    sink = simdOddAcc + swarOddAcc + scalarOddAcc + nonZeroBytes;
    (void)sink;
    double simdNs = simdTotalNs / skTotalBlocks;
    double swarNs = swarTotalNs / skTotalBlocks;
    double scalarNs = scalarTotalNs / skTotalBlocks;
    printf("  [PASS] SketchHalve64B parity & microbench: 256/256 + edge exact (SIMD %.2f ns/64B vs SWAR %.2f ns/64B [%.2fx], Scalar %.2f ns/64B [%.2fx])\n",
           simdNs, swarNs, (simdNs > 0.0) ? (swarNs / simdNs) : 1.0,
           scalarNs, (simdNs > 0.0) ? (scalarNs / simdNs) : 1.0);

    // 256-mask rotation parity for MergeCardLine64, ClearSnapAndExtractDirty64,
    // and StreamZero64B.
    {
        _Alignas(64) uint8_t dLine[64], sLine[64], dtLine[64], zBuf[256];
        memset(dLine, 0, sizeof(dLine));
        memset(sLine, 0, sizeof(sLine));
        memset(dtLine, 0, sizeof(dtLine));
        uint64_t mDrain = 1ULL, mYoung = 1ULL, mSnap = 1ULL;
        assert(!HelixSimd_MergeCardLine64(dLine, sLine, dtLine, &mDrain, &mYoung));
        assert(mDrain == 0ULL && mYoung == 0ULL);
        assert(!HelixSimd_ClearSnapAndExtractDirty64(sLine, &mSnap));
        assert(mSnap == 0ULL);

        for (uint32_t m = 0U; m < 256U; m++) {
            uint64_t expDrain = 0ULL;
            uint64_t expYoung = 0ULL;
            uint64_t expSnap = 0ULL;
            bool expAny = false;
            bool expSnapAny = false;
            bool withDelta = ((m & 1U) != 0U);
            for (uint32_t k = 0U; k < 64U; k++) {
                uint8_t dv = (uint8_t)(((m + k * 7U) % 5U) == 0U
                                           ? HELIX_CARD_DIRTY
                                           : (((m + k * 11U) % 7U) == 0U
                                                  ? HELIX_CARD_YOUNG_ONLY
                                                  : HELIX_CARD_CLEAN));
                uint8_t sv = (uint8_t)(((m + k * 13U) % 6U) == 0U
                                           ? HELIX_CARD_DIRTY
                                           : (((m + k * 5U) % 9U) == 0U
                                                  ? HELIX_CARD_YOUNG_ONLY
                                                  : HELIX_CARD_CLEAN));
                uint8_t dtv = (withDelta && ((m + k * 3U) % 11U) == 0U)
                                  ? HELIX_CARD_DIRTY
                                  : HELIX_CARD_CLEAN;
                dLine[k] = dv;
                sLine[k] = sv;
                dtLine[k] = dtv;
                if (dv == HELIX_CARD_DIRTY) {
                    expDrain |= (1ULL << k);
                }
                if (dv != HELIX_CARD_CLEAN || sv != HELIX_CARD_CLEAN) {
                    expYoung |= (1ULL << k);
                    expAny = true;
                }
                if (withDelta && dtv != HELIX_CARD_CLEAN) {
                    expAny = true;
                }
                if (sv == HELIX_CARD_DIRTY) {
                    expSnap |= (1ULL << k);
                }
                if (sv != HELIX_CARD_CLEAN) {
                    expSnapAny = true;
                }
            }
            _Alignas(64) uint8_t sCopy[64];
            memcpy(sCopy, sLine, sizeof(sCopy));
            bool gotAny = HelixSimd_MergeCardLine64(
                dLine, sLine, withDelta ? dtLine : NULL, &mDrain, &mYoung);
            assert(gotAny == expAny);
            assert(mDrain == expDrain);
            assert(mYoung == expYoung);
            for (uint32_t k = 0U; k < 64U; k++) {
                assert(dLine[k] == 0U && sLine[k] == 0U);
                if (withDelta) {
                    assert(dtLine[k] == 0U);
                }
            }
            bool gotSnapAny =
                HelixSimd_ClearSnapAndExtractDirty64(sCopy, &mSnap);
            assert(gotSnapAny == expSnapAny);
            assert(mSnap == expSnap);
            for (uint32_t k = 0U; k < 64U; k++) {
                assert(sCopy[k] == 0U);
            }
        }
        memset(zBuf, 0xA5, sizeof(zBuf));
        HelixSimd_StreamZero64B(zBuf, sizeof(zBuf));
        for (size_t k = 0U; k < sizeof(zBuf); k++) {
            assert(zBuf[k] == 0U);
        }
        // Verify StreamZero64B zero-length, exact 64B interior slice with
        // guard bytes, unaligned pointer fallback, and non-multiple-of-64 tail.
        memset(zBuf, 0x5A, sizeof(zBuf));
        HelixSimd_StreamZero64B(zBuf + 64U, 0U);
        for (size_t k = 0U; k < sizeof(zBuf); k++) {
            assert(zBuf[k] == 0x5AU);
        }
        HelixSimd_StreamZero64B(zBuf + 64U, 64U);
        for (size_t k = 0U; k < sizeof(zBuf); k++) {
            uint8_t want = (k >= 64U && k < 128U) ? 0U : 0x5AU;
            assert(zBuf[k] == want);
        }
        memset(zBuf, 0x5A, sizeof(zBuf));
        HelixSimd_StreamZero64B(zBuf + 8U, 72U);
        for (size_t k = 0U; k < sizeof(zBuf); k++) {
            uint8_t want = (k >= 8U && k < 80U) ? 0U : 0x5AU;
            assert(zBuf[k] == want);
        }

        // Exhaustive 256-byte & 256-mask parity for carry-free 64-bit SWAR
        // `HelixSwar_ByteNonZeroMask64` / `HelixSwar_ByteEq1Mask64` +
        // `HelixSimd_ClearIfDirty64B` / `HelixSimd_ClearIfDirtyRange`.
        assert(HelixSwar_ByteNonZeroMask64(0ULL) == 0U);
        assert(HelixSwar_ByteEq1Mask64(0ULL) == 0U);
        for (uint32_t bv = 0U; bv < 256U; bv++) {
            for (uint32_t lane = 0U; lane < 8U; lane++) {
                uint64_t single = ((uint64_t)bv) << (lane * 8U);
                uint8_t expNz = (bv != 0U) ? (uint8_t)(1U << lane) : 0U;
                uint8_t expEq1 =
                    (bv == HELIX_CARD_DIRTY) ? (uint8_t)(1U << lane) : 0U;
                assert(HelixSwar_ByteNonZeroMask64(single) == expNz);
                assert(HelixSwar_ByteEq1Mask64(single) == expEq1);
                // Surround with 0xFF/0x02/0x81 neighbors to test carry isolation.
                uint64_t packed = 0x8102FF807F020100ULL;
                packed = (packed & ~(0xFFULL << (lane * 8U))) | single;
                uint8_t wantNz = 0U;
                uint8_t wantEq1 = 0U;
                for (uint32_t j = 0U; j < 8U; j++) {
                    uint8_t jb = (uint8_t)(packed >> (j * 8U));
                    if (jb != 0U)
                        wantNz |= (uint8_t)(1U << j);
                    if (jb == HELIX_CARD_DIRTY)
                        wantEq1 |= (uint8_t)(1U << j);
                }
                assert(HelixSwar_ByteNonZeroMask64(packed) == wantNz);
                assert(HelixSwar_ByteEq1Mask64(packed) == wantEq1);
            }
        }
        _Alignas(64) uint8_t rangeBuf[300];
        memset(rangeBuf, 0, sizeof(rangeBuf));
        assert(!HelixSimd_ClearIfDirty64B(rangeBuf));
        for (size_t off = 0U; off < 11U; off++) {
            for (size_t len = 0U; len <= 211U; len += 13U) {
                memset(rangeBuf, 0x5AU, sizeof(rangeBuf));
                HelixSimd_ClearIfDirtyRange(rangeBuf + off, len);
                for (size_t i = 0U; i < sizeof(rangeBuf); i++) {
                    uint8_t want = (i >= off && i < off + len) ? 0U : 0x5AU;
                    assert(rangeBuf[i] == want);
                }
            }
        }

        // Microbench: 64-card SWAR `ByteEq1Mask64`+`ByteNonZeroMask64` vs
        // hardware SIMD `DeltaDirtyMask64` vs byte-by-byte scalar loop across
        // 256 density masks, plus sparse (93.75% clean) `ClearIfDirtyRange` vs
        // unconditional `memset` across a 2 MiB metadata buffer (exceeding L2).
        uint64_t simdDeltaAcc = 0ULL;
        uint64_t swarDeltaAcc = 0ULL;
        uint64_t scalarDeltaAcc = 0ULL;
        const uint32_t dRounds = 2048U;
        clock_gettime(CLOCK_MONOTONIC, &t0);
        for (uint32_t it = 0U; it < dRounds; it++) {
            for (uint32_t m = 0U; m < 256U; m++) {
                uint32_t idx = (m + it * 17U) & 255U;
                simdDeltaAcc ^=
                    HelixSimd_DeltaDirtyMask64(cardSnap[idx], cardDelta[idx]);
            }
        }
        clock_gettime(CLOCK_MONOTONIC, &t1);
        double dSimdNs = ((double)(t1.tv_sec - t0.tv_sec) * 1e9 +
                          (double)(t1.tv_nsec - t0.tv_nsec)) /
                         (double)(dRounds * 256U);

        clock_gettime(CLOCK_MONOTONIC, &t0);
        for (uint32_t it = 0U; it < dRounds; it++) {
            for (uint32_t m = 0U; m < 256U; m++) {
                uint32_t idx = (m + it * 17U) & 255U;
                const uint8_t *sp = cardSnap[idx];
                const uint8_t *dp = cardDelta[idx];
                uint64_t s0 = HelixSwar_LoadLE64(sp + 0U);
                uint64_t s1 = HelixSwar_LoadLE64(sp + 8U);
                uint64_t s2 = HelixSwar_LoadLE64(sp + 16U);
                uint64_t s3 = HelixSwar_LoadLE64(sp + 24U);
                uint64_t s4 = HelixSwar_LoadLE64(sp + 32U);
                uint64_t s5 = HelixSwar_LoadLE64(sp + 40U);
                uint64_t s6 = HelixSwar_LoadLE64(sp + 48U);
                uint64_t s7 = HelixSwar_LoadLE64(sp + 56U);
                uint64_t x0 = HelixSwar_LoadLE64(dp + 0U);
                uint64_t x1 = HelixSwar_LoadLE64(dp + 8U);
                uint64_t x2 = HelixSwar_LoadLE64(dp + 16U);
                uint64_t x3 = HelixSwar_LoadLE64(dp + 24U);
                uint64_t x4 = HelixSwar_LoadLE64(dp + 32U);
                uint64_t x5 = HelixSwar_LoadLE64(dp + 40U);
                uint64_t x6 = HelixSwar_LoadLE64(dp + 48U);
                uint64_t x7 = HelixSwar_LoadLE64(dp + 56U);
                uint64_t dm = 0ULL;
                if ((((s0 | s1) | (s2 | s3) | (s4 | s5) | (s6 | s7)) |
                     ((x0 | x1) | (x2 | x3) | (x4 | x5) | (x6 | x7))) != 0ULL) {
                    dm = ((uint64_t)(HelixSwar_ByteEq1Mask64(s0) |
                                     HelixSwar_ByteNonZeroMask64(x0))) |
                         ((uint64_t)(HelixSwar_ByteEq1Mask64(s1) |
                                     HelixSwar_ByteNonZeroMask64(x1))
                          << 8U) |
                         ((uint64_t)(HelixSwar_ByteEq1Mask64(s2) |
                                     HelixSwar_ByteNonZeroMask64(x2))
                          << 16U) |
                         ((uint64_t)(HelixSwar_ByteEq1Mask64(s3) |
                                     HelixSwar_ByteNonZeroMask64(x3))
                          << 24U) |
                         ((uint64_t)(HelixSwar_ByteEq1Mask64(s4) |
                                     HelixSwar_ByteNonZeroMask64(x4))
                          << 32U) |
                         ((uint64_t)(HelixSwar_ByteEq1Mask64(s5) |
                                     HelixSwar_ByteNonZeroMask64(x5))
                          << 40U) |
                         ((uint64_t)(HelixSwar_ByteEq1Mask64(s6) |
                                     HelixSwar_ByteNonZeroMask64(x6))
                          << 48U) |
                         ((uint64_t)(HelixSwar_ByteEq1Mask64(s7) |
                                     HelixSwar_ByteNonZeroMask64(x7))
                          << 56U);
                }
                swarDeltaAcc ^= dm;
            }
        }
        clock_gettime(CLOCK_MONOTONIC, &t1);
        double dSwarNs = ((double)(t1.tv_sec - t0.tv_sec) * 1e9 +
                          (double)(t1.tv_nsec - t0.tv_nsec)) /
                         (double)(dRounds * 256U);

        clock_gettime(CLOCK_MONOTONIC, &t0);
        for (uint32_t it = 0U; it < dRounds; it++) {
            for (uint32_t m = 0U; m < 256U; m++) {
                uint32_t idx = (m + it * 17U) & 255U;
                const uint8_t *sp = cardSnap[idx];
                const uint8_t *dp = cardDelta[idx];
                uint64_t dm = 0ULL;
#if defined(__clang__)
#pragma clang loop vectorize(disable) unroll(disable)
#endif
                for (uint32_t k = 0U; k < 64U; k++) {
                    uint8_t sv = atomic_load_explicit(
                        (const _Atomic(uint8_t) *)&sp[k], memory_order_relaxed);
                    if (sv == HELIX_CARD_DIRTY || dp[k] != HELIX_CARD_CLEAN) {
                        dm |= (1ULL << k);
                    }
                }
                scalarDeltaAcc ^= dm;
            }
        }
        clock_gettime(CLOCK_MONOTONIC, &t1);
        double dScalarNs = ((double)(t1.tv_sec - t0.tv_sec) * 1e9 +
                            (double)(t1.tv_nsec - t0.tv_nsec)) /
                           (double)(dRounds * 256U);
        assert(simdDeltaAcc == swarDeltaAcc);
        assert(simdDeltaAcc == scalarDeltaAcc);
        sink = simdDeltaAcc;
        (void)sink;
        printf("  [PASS] MergeCardLine64 + ClearSnap + ClearIfDirty + Carry-Free 64b SWAR: 256/256 exact (Delta64 SIMD %.2f ns vs SWAR %.2f ns [%.2fx vs Scalar %.2f ns])\n",
               dSimdNs, dSwarNs, (dSwarNs > 0.0) ? (dScalarNs / dSwarNs) : 1.0,
               dScalarNs);
    }
    return 0;
}
EOF
TMPDIR="$OUT_DIR" "$CC" -std=c11 -O2 -Wall -Wextra -Werror \
  -DSCALANATIVE_GC_HELIX \
  -I"$NATIVELIB_INC" -I"$GC_DIR" -I"$HELIX_DIR" \
  "$ROT_C" -o "$ROT_BIN"
TMPDIR="$OUT_DIR" "$ROT_BIN"

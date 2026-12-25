#!/usr/bin/env bash
set -euo pipefail

# =============================================================================
# Helix GC Zero-Drift CBMC Gate (Bit-Precise Real-C Model Checking)
# =============================================================================
# Directly verifies real production C11 files (`HelixGrouping.c`,
# `HelixAssist.c`, `HelixPolicy.c`, `HelixMemoryControl.c`, plus direct-header
# proofs over `HelixSimd.h` [C11 scalar/SWAR parity under `-DHELIX_SIMD_TSAN=1`;
# hardware NEON/AVX2 lane parity is verified by `check-helix-mca.sh` Gate 3/3],
# `HelixBitmap.h`, `HelixCompressedRefs.h`, and `HelixObject.h`) without
# hand-copied mirror models:
#   - Gate A (Negative Self-Test): `-DHELIX_CBMC_BROKEN_MODEL=1` MUST fail with
#     `VERIFICATION FAILED` (non-vacuity proof).
#   - Gate B (Production Proofs): MUST pass with `VERIFICATION SUCCESSFUL`
#     under `--bounds-check --pointer-check --signed-overflow-check
#     --undefined-shift-check`.

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
CBMC_DIR="$ROOT/nativelib/src/test/formal/helix/cbmc"
HELIX_DIR="$ROOT/nativelib/src/main/resources/scala-native/gc/helix"
REQUIRE_CBMC="${REQUIRE_CBMC:-${REQUIRE_ALL_FORMAL:-0}}"
case "$REQUIRE_CBMC" in
  0|1) ;;
  *) echo "ERROR: REQUIRE_CBMC/REQUIRE_ALL_FORMAL must be 0 or 1, got '$REQUIRE_CBMC'." >&2; exit 2 ;;
esac
CBMC_BIN="${CBMC_BIN:-$(command -v cbmc 2>/dev/null || true)}"

if [[ -z "$CBMC_BIN" || ! -x "$CBMC_BIN" ]]; then
  if [[ "$REQUIRE_CBMC" == "1" ]]; then
    echo "ERROR: cbmc not found (install via 'brew install cbmc' or set CBMC_BIN)." >&2
    exit 1
  fi
  echo "=== [CBMC Gate] Optional — Not Installed (skip; set REQUIRE_CBMC=1 to fail-closed) ==="
  exit 0
fi

COMMON_FLAGS=(
  --slice-formula
  --bounds-check
  --pointer-check
  --signed-overflow-check
  --undefined-shift-check
  --unwind 7
  --unwindset HelixGroupPlan_Reset.0:33,HelixGroupPlan_Destroy.0:33,HelixPolicy_ChooseRegionShiftEx.0:15,HelixPolicy_ChooseRegionShiftEx.1:15,HelixPolicy_ChooseRegionShift.0:15,HelixPolicy_ChooseRegionShift.1:15,HelixPolicy_ComputeNextTenuringThreshold.0:10,HelixPolicy_ComputeNextTenuringThreshold.1:10,main.0:10
  --unwinding-assertions
  -DHELIX_SIMD_TSAN=1
  -DSCALANATIVE_GC_HELIX
  -DSCALANATIVE_MULTITHREADING_ENABLED
  -DSCALANATIVE_GC_CONFIG_LOG_LEVEL=0
  -DSCALANATIVE_GC_CONFIG_TIME_RATIO=0.05
  -DSCALANATIVE_GC_CONFIG_MAX_FREE_RATIO=0.7
  -DSCALANATIVE_GC_CONFIG_FREE_RATIO=0.5
  -DSCALANATIVE_GC_CONFIG_SYNC_TIMEOUT_MS=5000
  -DSCALANATIVE_GC_CONFIG_SYNC_WARNING_INTERVAL_MS=1000
  -DSCALANATIVE_GC_CONFIG_STATS_ENABLED=1
  -DSCALANATIVE_GC_CONFIG_METRICS_ENABLED=1
  "-I$CBMC_DIR"
  "-I$ROOT/nativelib/src/main/resources/scala-native"
  "-I$ROOT/nativelib/src/main/resources/scala-native/gc"
  "-I$HELIX_DIR"
)

run_case() {
  local name="$1"
  local harness="$2"
  local extra_unwind="$3"
  shift 3
  local extra_defs=()
  if [[ $# -gt 0 ]]; then
    extra_defs=("$@")
  fi
  local cbmc_extra=()
  local clang_defs=()
  if [[ -n "$extra_unwind" ]]; then
    cbmc_extra+=(--unwindset "$extra_unwind")
  fi
  if [[ ${#extra_defs[@]} -gt 0 ]]; then
    cbmc_extra+=("${extra_defs[@]}")
    local skip_next=0
    for d in "${extra_defs[@]}"; do
      if [[ "$skip_next" -eq 1 ]]; then
        skip_next=0
        continue
      fi
      case "$d" in
        --32|--64) ;;
        --arch) skip_next=1 ;;
        *) clang_defs+=("$d") ;;
      esac
    done
  fi

  echo "--- CBMC Case: $name ---"
  if command -v clang >/dev/null 2>&1; then
    clang -fsyntax-only -std=gnu11 -Wall -Wextra -Werror -Wno-unused-parameter -Wno-sign-compare \
      -DSCALANATIVE_GC_HELIX -DSCALANATIVE_MULTITHREADING_ENABLED \
      -DSCALANATIVE_GC_CONFIG_LOG_LEVEL=0 -DSCALANATIVE_GC_CONFIG_TIME_RATIO=0.05 \
      -DSCALANATIVE_GC_CONFIG_MAX_FREE_RATIO=0.7 -DSCALANATIVE_GC_CONFIG_FREE_RATIO=0.5 \
      -DSCALANATIVE_GC_CONFIG_SYNC_TIMEOUT_MS=5000 -DSCALANATIVE_GC_CONFIG_SYNC_WARNING_INTERVAL_MS=1000 \
      -DSCALANATIVE_GC_CONFIG_STATS_ENABLED=1 -DSCALANATIVE_GC_CONFIG_METRICS_ENABLED=1 \
      "-I$CBMC_DIR" \
      "-I$ROOT/nativelib/src/main/resources/scala-native" \
      "-I$ROOT/nativelib/src/main/resources/scala-native/gc" \
      "-I$HELIX_DIR" \
      ${clang_defs[@]+"${clang_defs[@]}"} \
      "$CBMC_DIR/$harness"
  fi
  set +e
  neg_out="$("$CBMC_BIN" "${COMMON_FLAGS[@]}" --stop-on-fail ${cbmc_extra[@]+"${cbmc_extra[@]}"} -DHELIX_CBMC_BROKEN_MODEL=1 "$CBMC_DIR/$harness" 2>&1)"
  neg_rc=$?
  set -e
  if [[ "$neg_rc" -eq 0 ]] || ! printf '%s\n' "$neg_out" | grep -q "VERIFICATION FAILED" || \
     ! printf '%s\n' "$neg_out" | grep -qE "assertion .*: FAILURE|^[[:space:]]*assertion "; then
    echo "FAIL [CBMC Gate A]: $name broken model did NOT fail an assertion (rc=$neg_rc)!" >&2
    echo "$neg_out" | tail -n 30 >&2
    exit 1
  fi
  echo "  [Gate A Self-Test PASS] $name -> rejected broken model (VERIFICATION FAILED)"

  set +e
  pos_out="$("$CBMC_BIN" "${COMMON_FLAGS[@]}" ${cbmc_extra[@]+"${cbmc_extra[@]}"} "$CBMC_DIR/$harness" 2>&1)"
  pos_rc=$?
  set -e
  if [[ "$pos_rc" -ne 0 ]] || ! printf '%s\n' "$pos_out" | grep -q "VERIFICATION SUCCESSFUL"; then
    echo "FAIL [CBMC Gate B]: $name production proof failed (rc=$pos_rc)!" >&2
    echo "$pos_out" | tail -n 40 >&2
    exit 1
  fi
  echo "  [Gate B PASS] $name -> VERIFICATION SUCCESSFUL"
}

SIMD_UNWIND="HelixSimd_SpanPopcount16.0:18,HelixSimd_InHeapMask16Compressed.0:18,HelixSimd_FilterHeapRefs16Compressed.0:18,HelixSwar_InHeapMask8.0:10,refPopcount8.0:10,refPopcount64.0:66,main.0:18,main.1:18,main.2:18,main.3:18"

echo "=== [Zero-Drift CBMC Gate] $("$CBMC_BIN" --version) ==="
run_case "HelixGrouping (256MiB strict cap & stale groupId)" "cbmc_grouping_harness.c" ""
run_case "HelixGrouping --32 (32-bit 256MiB cap & totalHeap uint64)" "cbmc_grouping_harness.c" "" --32 --arch i386
run_case "HelixGrouping (4x Medium Super-Region atomicity & pin closure)" "cbmc_grouping_harness.c" "" -DHELIX_CBMC_SUPER_MODEL=1
run_case "HelixAssist (Young CSet/Reserve/OldTrigger bit-precise math)" "cbmc_assist_budget_harness.c" ""
run_case "HelixAssist --32 (32-bit Young CSet/Reserve/OldTrigger)" "cbmc_assist_budget_harness.c" "" --32 --arch i386
run_case "HelixPolicy (RegionShift/Gaps/Hysteresis/YoungTrigger/Tenuring)" "cbmc_policy_harness.c" ""
run_case "HelixPolicy --32 (32-bit micro-region/Gaps/Hysteresis/Tenuring)" "cbmc_policy_harness.c" "" --32 --arch i386
run_case "HelixBackingStore & Micro-Regions --64 (No-MMU SRAM arena & budget)" "cbmc_backing_store_32bit_harness.c" ""
run_case "HelixBackingStore & Micro-Regions --32 (32-bit No-MMU SRAM arena & budget)" "cbmc_backing_store_32bit_harness.c" "" --32 --arch i386
run_case "HelixMemoryControl (Cgroup/SoftMax/Grow/OldHeadroom/MaxYoung)" "cbmc_memory_control_harness.c" ""
run_case "HelixPlatformPolicy & HelixFramePacing (6 platforms/budgets/VSync)" "cbmc_platform_frame_harness.c" ""
run_case "HelixSimd/Bitmap/CompressedRefs/LockWord (Shift=3, 8B)" "cbmc_simd_bitmap_refs_harness.c" "$SIMD_UNWIND" -DSCALANATIVE_HELIX_COMPRESSED_SHIFT=3
run_case "HelixSimd/Bitmap/CompressedRefs/LockWord (Shift=4, 16B)" "cbmc_simd_bitmap_refs_harness.c" "$SIMD_UNWIND" -DSCALANATIVE_HELIX_COMPRESSED_SHIFT=4
echo "ALL HELIX GC CBMC REAL-C PROOFS PASSED."

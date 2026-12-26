#!/usr/bin/env bash
set -euo pipefail

# =============================================================================
# Helix GC Zero-Drift CBMC Gate (Bit-Precise Real-C Model Checking)
# =============================================================================
# Directly verifies real production C11 files (`HelixGrouping.c`,
# `HelixAssist.c`, `HelixPolicy.c`, `HelixMemoryControl.c`, `HelixBackingStore.c`,
# `HelixPlatformPolicy.c`, `HelixFramePacing.c`, plus direct-header proofs over
# `HelixSimd.h`, `HelixFreqSketch.h`, `HelixDecayWheel.h`, `HelixBitmap.h`,
# `HelixCompressedRefs.h`, and `HelixObject.h`) without hand-copied mirror
# models:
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

SOLVER_FLAGS=()
if "$CBMC_BIN" --sat-solver cadical --version >/dev/null 2>&1; then
  SOLVER_FLAGS+=(--sat-solver cadical)
fi

COMMON_FLAGS=(
  "${SOLVER_FLAGS[@]}"
  --slice-formula
  --memory-leak-check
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

if [[ -n "${CBMC_JOBS:-}" ]]; then
  case "$CBMC_JOBS" in
    ''|*[!0-9]*) echo "ERROR: CBMC_JOBS must be a positive integer, got '$CBMC_JOBS'." >&2; exit 2 ;;
  esac
  MAX_JOBS="$CBMC_JOBS"
  [[ "$MAX_JOBS" -lt 1 ]] && MAX_JOBS=1
else
  NCPU="$(sysctl -n hw.ncpu 2>/dev/null || nproc 2>/dev/null || echo 4)"
  MAX_JOBS=$(( NCPU > 6 ? 6 : NCPU ))
  [[ "$MAX_JOBS" -lt 1 ]] && MAX_JOBS=1
fi

mkdir -p "$ROOT/target/Debug/formal-runs"
LOG_DIR="$(mktemp -d "$ROOT/target/Debug/formal-runs/cbmc_logs.XXXXXX")"
CASE_PIDS=()
cleanup_cbmc() {
  if [[ ${#CASE_PIDS[@]} -gt 0 ]]; then
    kill "${CASE_PIDS[@]}" 2>/dev/null || true
  fi
  rm -rf "$LOG_DIR"
}
trap cleanup_cbmc EXIT INT TERM

CASE_LOGS=()
CASE_NAMES=()
CASE_IDX=0

run_case_sync() {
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
        --32|--64|--no-array-field-sensitivity|--drop-unused-functions) ;;
        --arch|--sat-solver) skip_next=1 ;;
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

run_case() {
  local idx="$CASE_IDX"
  CASE_IDX=$((CASE_IDX + 1))
  local log_file="$LOG_DIR/case_${idx}.log"
  CASE_NAMES+=("$1")
  CASE_LOGS+=("$log_file")
  # Throttle active background jobs to MAX_JOBS (Bash 3.2 compatible on macOS).
  while [[ "$(jobs -pr | wc -l | tr -d ' ')" -ge "$MAX_JOBS" ]]; do
    sleep 0.2
  done
  ( run_case_sync "$@" ) >"$log_file" 2>&1 &
  CASE_PIDS+=("$!")
}

SIMD_UNWIND="HelixSimd_SpanPopcount16.0:18,HelixSimd_InHeapMask16Compressed.0:18,HelixSimd_FilterHeapRefs16Compressed.0:18,HelixSwar_InHeapMask8.0:10,refPopcount8.0:10,refPopcount64.0:66,main.0:18,main.1:18,main.2:18,main.3:18"
DECAY_CORE_UNWIND="HelixDecayWheel_Init.0:4,HelixDecayWheel_Init.1:130,HelixDecayWheel_Init.2:5,HelixDecayWheel_NextExpirationDelayNs.0:4,HelixDecayWheel_NextExpirationDelayNs.1:4,refFindNextCyclic.0:65,refCyclicRangeMask.0:65"
DECAY_ADV_UNWIND="HelixDecayWheel_Init.0:4,HelixDecayWheel_Init.1:130,HelixDecayWheel_Init.2:4,HelixDecayWheel_Advance.0:4,HelixDecayWheel_Advance.1:4,HelixDecayWheel_Advance.2:4,HelixDecayWheel_NextExpirationDelayNs.0:4,HelixDecayWheel_NextExpirationDelayNs.1:4"

echo "=== [Zero-Drift CBMC Gate] $("$CBMC_BIN" --version) (jobs=$MAX_JOBS) ==="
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
run_case "HelixDecayWheel Core + HelixPacer + CyclicSimd --64" "cbmc_decay_wheel_harness.c" "$DECAY_CORE_UNWIND" --no-array-field-sensitivity --drop-unused-functions -DHELIX_CBMC_DECAY_MODE=1
run_case "HelixDecayWheel Core + HelixPacer + CyclicSimd --32 (i386)" "cbmc_decay_wheel_harness.c" "$DECAY_CORE_UNWIND" --no-array-field-sensitivity --drop-unused-functions -DHELIX_CBMC_DECAY_MODE=1 --32 --arch i386
run_case "HelixDecayWheel Advance Rewind & Lossless Drain --64" "cbmc_decay_wheel_harness.c" "$DECAY_ADV_UNWIND" --no-array-field-sensitivity --drop-unused-functions -DHELIX_CBMC_DECAY_MODE=2
run_case "HelixDecayWheel Advance Rewind & Lossless Drain --32 (i386)" "cbmc_decay_wheel_harness.c" "$DECAY_ADV_UNWIND" --no-array-field-sensitivity --drop-unused-functions -DHELIX_CBMC_DECAY_MODE=2 --32 --arch i386
run_case "HelixDecayWheel L1/L2 Cascade & Expiry --64" "cbmc_decay_wheel_harness.c" "$DECAY_ADV_UNWIND" --no-array-field-sensitivity --drop-unused-functions -DHELIX_CBMC_DECAY_MODE=3
run_case "HelixDecayWheel L1/L2 Cascade & Expiry --32 (i386)" "cbmc_decay_wheel_harness.c" "$DECAY_ADV_UNWIND" --no-array-field-sensitivity --drop-unused-functions -DHELIX_CBMC_DECAY_MODE=3 --32 --arch i386
run_case "HelixRegion Conservation & Zero-Orphan --64" "cbmc_region_conservation_harness.c" "" --drop-unused-functions
run_case "HelixRegion Conservation & Zero-Orphan --32 (i386)" "cbmc_region_conservation_harness.c" "" --drop-unused-functions --32 --arch i386

FAILED=0
for ((i = 0; i < CASE_IDX; i++)); do
  set +e
  wait "${CASE_PIDS[$i]}"
  rc=$?
  set -e
  cat "${CASE_LOGS[$i]}"
  if [[ "$rc" -ne 0 ]]; then
    echo "FAIL [CBMC]: Case '${CASE_NAMES[$i]}' exited with rc=$rc" >&2
    FAILED=1
  fi
done

if [[ "$FAILED" -ne 0 ]]; then
  exit 1
fi
echo "ALL $CASE_IDX HELIX GC CBMC REAL-C PROOFS PASSED."

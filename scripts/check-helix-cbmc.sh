#!/usr/bin/env bash
set -euo pipefail

# =============================================================================
# Helix GC Zero-Drift CBMC Gate (Bit-Precise Real-C Model Checking)
# =============================================================================
# Directly verifies real production C11 files (`HelixGrouping.c`,
# `HelixAssist.c`) without hand-copied mirror models:
#   - Gate A (Negative Self-Test): `-DHELIX_CBMC_BROKEN_MODEL=1` MUST fail with
#     `VERIFICATION FAILED` (non-vacuity proof).
#   - Gate B (Production Proofs): MUST pass with `VERIFICATION SUCCESSFUL`
#     under `--bounds-check --pointer-check --signed-overflow-check
#     --undefined-shift-check`.

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
CBMC_DIR="$ROOT/nativelib/src/test/formal/helix/cbmc"
HELIX_DIR="$ROOT/nativelib/src/main/resources/scala-native/gc/helix"
REQUIRE_CBMC="${REQUIRE_CBMC:-0}"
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
  --bounds-check
  --pointer-check
  --signed-overflow-check
  --undefined-shift-check
  --unwind 7
  --unwindset HelixGroupPlan_Reset.0:33,HelixGroupPlan_Destroy.0:33,HelixPolicy_ChooseRegionShift.0:14,HelixPolicy_ChooseRegionShift.1:14,HelixPolicy_ComputeNextTenuringThreshold.0:10,HelixPolicy_ComputeNextTenuringThreshold.1:10,main.0:10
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
      "$CBMC_DIR/$harness"
  fi
  set +e
  neg_out="$("$CBMC_BIN" "${COMMON_FLAGS[@]}" -DHELIX_CBMC_BROKEN_MODEL=1 "$CBMC_DIR/$harness" 2>&1)"
  neg_rc=$?
  set -e
  if [[ "$neg_rc" -eq 0 ]] || ! printf '%s\n' "$neg_out" | grep -q "VERIFICATION FAILED" || \
     ! printf '%s\n' "$neg_out" | grep -qE "assertion .*: FAILURE"; then
    echo "FAIL [CBMC Gate A]: $name broken model did NOT fail an assertion (rc=$neg_rc)!" >&2
    echo "$neg_out" | tail -n 30 >&2
    exit 1
  fi
  echo "  [Gate A Self-Test PASS] $name -> rejected broken model (VERIFICATION FAILED)"

  set +e
  pos_out="$("$CBMC_BIN" "${COMMON_FLAGS[@]}" "$CBMC_DIR/$harness" 2>&1)"
  pos_rc=$?
  set -e
  if [[ "$pos_rc" -ne 0 ]] || ! printf '%s\n' "$pos_out" | grep -q "VERIFICATION SUCCESSFUL"; then
    echo "FAIL [CBMC Gate B]: $name production proof failed (rc=$pos_rc)!" >&2
    echo "$pos_out" | tail -n 40 >&2
    exit 1
  fi
  echo "  [Gate B PASS] $name -> VERIFICATION SUCCESSFUL"
}

echo "=== [Zero-Drift CBMC Gate] $("$CBMC_BIN" --version) ==="
run_case "HelixGrouping (256MiB strict cap & stale groupId)" "cbmc_grouping_harness.c"
run_case "HelixAssist (Young CSet/Reserve/OldTrigger bit-precise math)" "cbmc_assist_budget_harness.c"
run_case "HelixPolicy (RegionShift/Gaps/Hysteresis/YoungTrigger/Tenuring)" "cbmc_policy_harness.c"
run_case "HelixMemoryControl (Cgroup/SoftMax/Grow/OldHeadroom/MaxYoung)" "cbmc_memory_control_harness.c"
echo "ALL HELIX GC CBMC REAL-C PROOFS PASSED."

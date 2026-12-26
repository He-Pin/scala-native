#!/usr/bin/env bash
set -euo pipefail

# Helix GC Layer 6 Formal Verification Gate: GenMC RC11 & ARMv8 DPOR Checker
#
# Exhaustively verifies Helix GC's 24 lock-free C11 weak-memory microkernels
# under RC11 and ARMv8 Dynamic Partial Order Reduction (DPOR), checking BOTH:
#   - Gate A (Negative Self-Test): `-DHELIX_GENMC_BROKEN_MODEL=1` MUST be
#     rejected by GenMC with a concrete safety/race/assertion failure (never a
#     docker or compilation error), proving every microkernel is non-vacuous.
#   - Gate B (Production Weak-Memory Proofs): Exact production C11 memory
#     orders MUST pass with 0 errors and > 0 complete executions explored (no
#     default `--unroll` cap, avoiding silent loop truncation).
#
# Execution backend (auto-detected):
#   1. Native `genmc` binary (`GENMC_BIN` or on `PATH`), OR
#   2. Official Docker image `genmc/genmc` (`GENMC_DOCKER_IMAGE`, default
#      `genmc/genmc:latest`) via a single reused container + parallel workers.

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
GENMC_DIR="$ROOT/nativelib/src/test/formal/helix/genmc"
GENMC_TMP_DIR="$ROOT/target/Debug/formal-runs/genmc"
GENMC_DOCKER_IMAGE="${GENMC_DOCKER_IMAGE:-genmc/genmc:latest}"
if [[ -n "${GENMC_MODEL:-}" ]]; then
  GENMC_MODELS="${GENMC_MODEL}"
else
  GENMC_MODELS="${GENMC_MODELS:-rc11 arm8}"
fi
# Omit `--unroll` by default so GenMC's spin-assume verifies unbounded loops
# without risk of silent loop-unroll truncation (optional override via env).
UNROLL_LIMIT="${GENMC_UNROLL:-}"
REQUIRE_GENMC="${REQUIRE_GENMC:-${REQUIRE_ALL_FORMAL:-0}}"
case "$REQUIRE_GENMC" in
  0|1) ;;
  *) echo "ERROR: REQUIRE_GENMC/REQUIRE_ALL_FORMAL must be 0 or 1, got '$REQUIRE_GENMC'." >&2; exit 2 ;;
esac

KERNELS=(
  "span_queue_dpor.c"
  "two_gear_cursor_dpor.c"
  "bitmap_materialize_dpor.c"
  "futex_sync_dpor.c"
  "evac_abort_dpor.c"
  "delta_demotion_dpor.c"
  "chasing_mode_dpor.c"
  "emergency_reserve_dpor.c"
  "membarrier_handshake_dpor.c"
  "satb_young_corun_dpor.c"
  "forkjoin_split_dpor.c"
  "chase_lev_chunk_dpor.c"
  "assist_gate_dpor.c"
  "stw_two_cycle_wake_dpor.c"
  "lvb_slot_selfheal_dpor.c"
  "active_pool_tlab_dpor.c"
  "vt_handle_dirty_dpor.c"
  "worker_spin_park_dpor.c"
  "span_ring_spmc_dpor.c"
  "termination_rendezvous_dpor.c"
  "caffeine_mpsc_drain_dpor.c"
  "workqueue_mpsc_dpor.c"
  "ttsp_target_wake_dpor.c"
  "satb_ragged_handshake_dpor.c"
)

# Resolve GenMC runner backend (native binary or Docker image).
BACKEND=""
DOCKER_PLATFORM_ARGS=()
GENMC_BIN="${GENMC_BIN:-$(command -v genmc 2>/dev/null || true)}"
if [[ -n "$GENMC_BIN" && -x "$GENMC_BIN" ]]; then
  BACKEND="native"
elif command -v docker >/dev/null 2>&1 && docker image inspect "$GENMC_DOCKER_IMAGE" >/dev/null 2>&1; then
  BACKEND="docker"
  IMG_ARCH="$(docker image inspect --format '{{.Architecture}}' "$GENMC_DOCKER_IMAGE" 2>/dev/null || true)"
  if [[ "$IMG_ARCH" == "amd64" ]]; then
    DOCKER_PLATFORM_ARGS=(--platform linux/amd64)
  fi
fi

if [[ -z "$BACKEND" ]]; then
  if [[ "$REQUIRE_GENMC" == "1" ]]; then
    echo "ERROR: GenMC not found (neither native 'genmc' nor Docker image '$GENMC_DOCKER_IMAGE')." >&2
    exit 1
  fi
  echo "=== [Layer 6] GenMC RC11/ARMv8 DPOR Gate (Optional — Not Installed) ==="
  echo "  [INFO] Install native 'genmc' or run 'docker pull genmc/genmc' (or set REQUIRE_GENMC=1 to fail-closed)."
  exit 0
fi

NCPU="$(sysctl -n hw.ncpu 2>/dev/null || nproc 2>/dev/null || echo 4)"
if [[ -n "${GENMC_JOBS:-}" ]]; then
  case "$GENMC_JOBS" in
    ''|*[!0-9]*) echo "ERROR: GENMC_JOBS must be a positive integer, got '$GENMC_JOBS'." >&2; exit 2 ;;
  esac
  MAX_JOBS=$((10#$GENMC_JOBS))
  if [[ "$MAX_JOBS" -lt 1 ]]; then
    echo "ERROR: GENMC_JOBS must be >= 1, got '$GENMC_JOBS'." >&2
    exit 2
  fi
else
  if [[ "$BACKEND" == "docker" ]]; then
    MAX_JOBS=$(( NCPU > 4 ? 4 : NCPU ))
  else
    MAX_JOBS=$(( NCPU > 6 ? 6 : NCPU ))
  fi
  [[ "$MAX_JOBS" -lt 1 ]] && MAX_JOBS=1
fi

mkdir -p "$ROOT/target/Debug/formal-runs"
LOG_DIR="$(mktemp -d "$ROOT/target/Debug/formal-runs/genmc_logs.XXXXXX")"
DOCKER_CID=""
JOB_PIDS=()
cleanup_genmc() {
  if [[ "${#JOB_PIDS[@]}" -gt 0 ]]; then
    kill "${JOB_PIDS[@]}" 2>/dev/null || true
  fi
  if [[ -n "$DOCKER_CID" ]]; then
    docker rm -f "$DOCKER_CID" >/dev/null 2>&1 || true
    DOCKER_CID=""
  fi
  rm -rf "$LOG_DIR"
}
trap cleanup_genmc EXIT
trap 'cleanup_genmc; exit 130' INT
trap 'cleanup_genmc; exit 143' TERM

if [[ "$BACKEND" == "docker" ]]; then
  DOCKER_CID="$(docker run -d --rm ${DOCKER_PLATFORM_ARGS[@]+"${DOCKER_PLATFORM_ARGS[@]}"} \
    -v "$GENMC_DIR:/work:ro" \
    -v "$ROOT/nativelib/src/main/resources/scala-native:/sn:ro" \
    "$GENMC_DOCKER_IMAGE" \
    sleep 3600)"
fi

run_genmc() {
  local model="$1"
  local kernel_file="$2"
  shift 2
  local extra_genmc_flags=()
  while [[ $# -gt 0 && "$1" != "--" ]]; do
    extra_genmc_flags+=("$1")
    shift
  done
  if [[ $# -gt 0 && "$1" == "--" ]]; then
    shift
  fi
  local extra_cflags=("$@")
  local flags=(
    "--${model}"
    "--disable-estimation"
  )
  if [[ -n "$UNROLL_LIMIT" ]]; then
    flags+=("--unroll=${UNROLL_LIMIT}")
  fi
  if [[ ${#extra_genmc_flags[@]} -gt 0 ]]; then
    flags+=("${extra_genmc_flags[@]}")
  fi
  flags+=("--" "-std=c11")
  if [[ ${#extra_cflags[@]} -gt 0 ]]; then
    flags+=("${extra_cflags[@]}")
  fi
  local job_id="${GENMC_JOB_ID:-$$}"
  if [[ "$BACKEND" == "native" ]]; then
    local job_tmp="$LOG_DIR/tmp_${job_id}"
    mkdir -p "$job_tmp"
    flags+=(
      "-I$ROOT/nativelib/src/main/resources/scala-native"
      "-I$ROOT/nativelib/src/main/resources/scala-native/gc"
      "-I$ROOT/nativelib/src/main/resources/scala-native/gc/helix"
    )
    TMPDIR="$job_tmp" "$GENMC_BIN" "${flags[@]}" "$GENMC_DIR/$kernel_file"
  else
    flags+=(
      "-I/sn"
      "-I/sn/gc"
      "-I/sn/gc/helix"
    )
    docker exec -e TMPDIR="/tmp/genmc_job_${job_id}" "$DOCKER_CID" \
      sh -c 'mkdir -p "$TMPDIR" && trap "rm -rf \"$TMPDIR\"" EXIT && genmc "$@"' \
      _ "${flags[@]}" "/work/$kernel_file"
  fi
}

check_gate_a_one() {
  local model="$1"
  local model_upper="$2"
  local label="$3"
  local kernel="$4"
  local allow_liveness="$5"
  shift 5
  set +e
  local out
  out="$(run_genmc "$model" "$kernel" "$@" 2>&1)"
  local rc=$?
  set -e
  if [[ "$rc" -eq 0 ]]; then
    echo "FAIL [Self-Test/${model_upper}]: $label unexpectedly PASSED!" >&2
    echo "$out" >&2
    return 1
  fi
  local err_pat="Error: Safety violation!|Error: Non-atomic race!|Error: Attempt to read from uninitialized memory!|Assertion violation:"
  if [[ "$allow_liveness" == "1" ]]; then
    err_pat="Error: Safety violation!|Error: Non-atomic race!|Error: Attempt to read from uninitialized memory!|Error: Deadlock!|Error: Liveness|Assertion violation:"
  fi
  local err_line
  err_line="$(printf '%s\n' "$out" | grep -m1 -E "$err_pat" || true)"
  if [[ -z "$err_line" ]]; then
    echo "FAIL [Self-Test/${model_upper}]: $label failed without a recognized GenMC safety/race error (rc=$rc; check compiler/docker error)!" >&2
    echo "$out" >&2
    return 1
  fi
  echo "  [Self-Test PASS] $label -> rejected broken model ($err_line)"
}

check_gate_b_one() {
  local model="$1"
  local model_upper="$2"
  local k="$3"
  set +e
  local out
  out="$(run_genmc "$model" "$k" 2>&1)"
  local rc=$?
  set -e
  if [[ "$rc" -ne 0 ]] || ! printf '%s\n' "$out" | grep -q "No errors were detected"; then
    echo "FAIL [Gate B/${model_upper}]: $k failed under GenMC --${model} (rc=$rc)!" >&2
    echo "$out" >&2
    return 1
  fi
  local exec_count
  exec_count="$(printf '%s\n' "$out" | sed -nE 's/^Number of complete executions explored:[[:space:]]*([0-9]+).*/\1/p' | head -n 1)"
  if [[ -z "$exec_count" || "$exec_count" -le 0 ]]; then
    echo "FAIL [Gate B/${model_upper}]: $k explored 0 complete executions (vacuous pass)!" >&2
    echo "$out" >&2
    return 1
  fi
  if printf '%s\n' "$out" | grep -q "Warning: Unordered writes!"; then
    local allow_var=""
    local allow_coh=""
    if [[ "$k" == "delta_demotion_dpor.c" ]]; then
      allow_var="(activeCardTable[0],"
      allow_coh="activeCardTable[0]:"
    elif [[ "$k" == "lvb_slot_selfheal_dpor.c" ]]; then
      allow_var="(heapSlot[0],"
      allow_coh="heapSlot[0]:"
    fi
    if [[ -z "$allow_var" ]] || ! printf '%s\n' "$out" | awk -v allow_var="$allow_var" -v allow_coh="$allow_coh" '
      BEGIN { in_warn = 0; in_coh = 0; bad = 0; seen = 0; ev1 = ""; ev2 = ""; ok1 = 0; ok2 = 0 }
      function finish_block() {
        if (in_warn) {
          if (ev1 == "" || ev2 == "" || !ok1 || !ok2) bad = 1
          in_warn = 0; in_coh = 0; ev1 = ""; ev2 = ""; ok1 = 0; ok2 = 0
        }
      }
      /Warning: Unordered writes!/ {
        finish_block()
        in_warn = 1; in_coh = 0; seen++
        next
      }
      in_warn && /^Event \([0-9]+, [0-9]+\) conflicts with event \([0-9]+, [0-9]+\) in graph:/ {
        if (ev1 != "") {
          if (!ok1 || !ok2) bad = 1
        }
        ok1 = 0; ok2 = 0; in_coh = 0
        line = $0
        sub(/^Event /, "", line)
        ev1 = line
        sub(/ conflicts with event .*/, "", ev1)
        ev2 = line
        sub(/.* conflicts with event /, "", ev2)
        sub(/ in graph:.*/, "", ev2)
        next
      }
      in_warn && /^Coherence:/ {
        in_coh = 1
        next
      }
      in_warn && in_coh {
        if ($0 == "" || /^Unordered writes/ || /^\*\*\*/) {
          finish_block()
          next
        }
        if (index($0, allow_coh) == 1) {
          if (index($0, ev1 ":") > 0) ok1 = 1
          if (index($0, ev2 ":") > 0) ok2 = 1
        }
        next
      }
      in_warn && ev1 != "" {
        if (index($0, ev1 ": ") > 0 && index($0, allow_var) > 0) ok1 = 1
        if (index($0, ev2 ": ") > 0 && index($0, allow_var) > 0) ok2 = 1
      }
      END {
        finish_block()
        exit (seen > 0 && !bad) ? 0 : 1
      }
    '; then
      echo "FAIL [Gate B/${model_upper}]: $k emitted unexpected GenMC 'Warning: Unordered writes!'!" >&2
      echo "$out" >&2
      return 1
    fi
  fi
  local wall_time
  wall_time="$(printf '%s\n' "$out" | sed -nE 's/^Total wall-clock time:[[:space:]]*(.*)$/\1/p' | head -n 1)"
  echo "  [PASS] $k -> 0 errors (${exec_count} complete ${model_upper} executions in ${wall_time:-?})"
}

JOB_LOGS=()
JOB_IDX=0
JOB_SEQ=0

spawn_job() {
  local idx="$JOB_IDX"
  JOB_IDX=$((JOB_IDX + 1))
  local seq="$JOB_SEQ"
  JOB_SEQ=$((JOB_SEQ + 1))
  local log="$LOG_DIR/job_${idx}.log"
  JOB_LOGS+=("$log")
  while [[ "$(jobs -pr | wc -l | tr -d ' ')" -ge "$MAX_JOBS" ]]; do
    sleep 0.05
  done
  ( GENMC_JOB_ID="${seq}_${idx}" "$@" ) >"$log" 2>&1 &
  JOB_PIDS+=("$!")
}

flush_jobs() {
  local fail=0
  for ((ji = 0; ji < JOB_IDX; ji++)); do
    set +e
    wait "${JOB_PIDS[$ji]}"
    local rc=$?
    set -e
    cat "${JOB_LOGS[$ji]}"
    if [[ "$rc" -ne 0 ]]; then
      fail=1
    fi
  done
  JOB_PIDS=()
  JOB_LOGS=()
  JOB_IDX=0
  if [[ "$fail" -ne 0 ]]; then
    exit 1
  fi
}

echo "=== [Layer 6] GenMC DPOR Weak-Memory Gate (backend=${BACKEND}, jobs=${MAX_JOBS}, models=${GENMC_MODELS}) ==="
if [[ "$BACKEND" == "native" ]]; then
  "$GENMC_BIN" --version | sed 's/^/  /'
else
  docker exec "$DOCKER_CID" genmc --version | sed 's/^/  /'
fi

for model in $GENMC_MODELS; do
  model_upper="$(printf '%s' "$model" | tr '[:lower:]' '[:upper:]')"
  echo ""
  echo "=== [GenMC/${model_upper} Gate A] Negative Self-Tests (-DHELIX_GENMC_BROKEN_MODEL=1 MUST FAIL) ==="
  for k in "${KERNELS[@]}"; do
    spawn_job check_gate_a_one "$model" "$model_upper" "$k" "$k" 1 -- -DHELIX_GENMC_BROKEN_MODEL=1
  done
  spawn_job check_gate_a_one "$model" "$model_upper" "delta_demotion_dpor.c (LVB promo-only)" "delta_demotion_dpor.c" 1 -- -DHELIX_GENMC_BROKEN_PROMO_MODEL=1
  spawn_job check_gate_a_one "$model" "$model_upper" "chasing_mode_dpor.c (unlocked LeaveChasingMode race)" "chasing_mode_dpor.c" 1 --disable-ipr --disable-sr -- -DHELIX_GENMC_BROKEN_RACE_MODEL=1
  spawn_job check_gate_a_one "$model" "$model_upper" "membarrier_handshake_dpor.c (IsAtSafepoint state-before-stackTop order)" "membarrier_handshake_dpor.c" 1 -- -DHELIX_GENMC_BROKEN_ORDER_MODEL=1
  for extra_macro in HELIX_GENMC_BROKEN_PIN_MODEL HELIX_GENMC_BROKEN_PREFWD_MODEL HELIX_GENMC_BROKEN_MIDFWD_MODEL; do
    spawn_job check_gate_a_one "$model" "$model_upper" "satb_young_corun_dpor.c (${extra_macro})" "satb_young_corun_dpor.c" 0 -- "-D${extra_macro}=1"
  done
  if [[ "$model" == "rc11" ]]; then
    spawn_job check_gate_a_one "$model" "$model_upper" "assist_gate_dpor.c (RC11 release/acquire SB)" "assist_gate_dpor.c" 0 -- -DHELIX_GENMC_BROKEN_ACQREL_MODEL=1
    spawn_job check_gate_a_one "$model" "$model_upper" "satb_ragged_handshake_dpor.c (RC11 release/acquire SB)" "satb_ragged_handshake_dpor.c" 0 -- -DHELIX_GENMC_BROKEN_ACQREL_MODEL=1
  fi
  spawn_job check_gate_a_one "$model" "$model_upper" "termination_rendezvous_dpor.c (relaxed workingWorkers)" "termination_rendezvous_dpor.c" 1 -- -DHELIX_GENMC_BROKEN_RELAXED_MODEL=1
  flush_jobs

  echo ""
  echo "=== [GenMC/${model_upper} Gate B] Production Helix C11 Exhaustive Verification ==="
  for k in "${KERNELS[@]}"; do
    spawn_job check_gate_b_one "$model" "$model_upper" "$k"
  done
  flush_jobs
done

echo ""
echo "ALL HELIX GC LAYER-6 GENMC (${GENMC_MODELS}) DPOR WEAK-MEMORY GATES PASSED."

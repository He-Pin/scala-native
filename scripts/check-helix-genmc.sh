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

unset RUN_DIR
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
GENMC_DIR="$ROOT/nativelib/src/test/formal/helix/genmc"
GENMC_DOCKER_IMAGE="${GENMC_DOCKER_IMAGE:-genmc/genmc:latest}"
case "$GENMC_DOCKER_IMAGE" in
  ''|-*) echo "ERROR: Invalid GENMC_DOCKER_IMAGE='$GENMC_DOCKER_IMAGE'." >&2; exit 2 ;;
esac
if [[ "${GENMC_MODEL+x}" == "x" ]]; then
  GENMC_MODELS="${GENMC_MODEL}"
else
  GENMC_MODELS="${GENMC_MODELS:-rc11 arm8}"
fi
REQUIRE_GENMC="${REQUIRE_GENMC:-${REQUIRE_ALL_FORMAL:-0}}"
case "$REQUIRE_GENMC" in
  0|1) ;;
  *) echo "ERROR: REQUIRE_GENMC/REQUIRE_ALL_FORMAL must be 0 or 1, got '$REQUIRE_GENMC'." >&2; exit 2 ;;
esac

# Omit `--unroll` by default so GenMC's spin-assume verifies unbounded loops
# without risk of silent loop-unroll truncation (disallowed in fail-closed pre-commit mode).
UNROLL_LIMIT=""
if [[ "${GENMC_UNROLL+x}" == "x" ]]; then
  case "$GENMC_UNROLL" in
    ''|*[!0-9]*|??????????*) echo "ERROR: GENMC_UNROLL must be a positive integer, got '$GENMC_UNROLL'." >&2; exit 2 ;;
  esac
  UNROLL_LIMIT=$((10#$GENMC_UNROLL))
  if [[ "$UNROLL_LIMIT" -lt 1 ]]; then
    echo "ERROR: GENMC_UNROLL must be >= 1, got '$GENMC_UNROLL'." >&2
    exit 2
  fi
  if [[ "$REQUIRE_GENMC" == "1" ]]; then
    echo "ERROR: GENMC_UNROLL bounded unrolling cannot be combined with REQUIRE_GENMC=1 / REQUIRE_ALL_FORMAL=1 exhaustive proof mode." >&2
    exit 2
  fi
fi

GENMC_DOCKER_TTL="${GENMC_DOCKER_TTL:-86400}"
case "$GENMC_DOCKER_TTL" in
  ''|*[!0-9]*|??????????*) echo "ERROR: GENMC_DOCKER_TTL must be an integer >= 60, got '$GENMC_DOCKER_TTL'." >&2; exit 2 ;;
esac
GENMC_DOCKER_TTL=$((10#$GENMC_DOCKER_TTL))
if [[ "$GENMC_DOCKER_TTL" -lt 60 ]]; then
  echo "ERROR: GENMC_DOCKER_TTL must be >= 60, got '$GENMC_DOCKER_TTL'." >&2
  exit 2
fi

# Validate models & GENMC_JOBS upfront (even if GenMC is optional & absent).
PARSED_MODELS=()
for _m in $GENMC_MODELS; do
  case "$_m" in
    rc11|arm8|imm|sc|lkmm) PARSED_MODELS+=("$_m") ;;
    *) echo "ERROR: Unsupported GenMC memory model '$_m' in GENMC_MODELS='$GENMC_MODELS' (expected rc11|arm8|imm|sc|lkmm)." >&2; exit 2 ;;
  esac
done
if [[ "${#PARSED_MODELS[@]}" -eq 0 ]]; then
  echo "ERROR: GENMC_MODELS/GENMC_MODEL specified zero memory models." >&2
  exit 2
fi

source "$ROOT/scripts/helix-host-resources.sh"
NCPU="$(helix_detect_effective_cpus)"
MEM_GIB="$(helix_detect_effective_mem_gib)"
EFF_MEM_GIB="$MEM_GIB"

if [[ "${GENMC_JOBS+x}" == "x" ]]; then
  case "$GENMC_JOBS" in
    ''|*[!0-9]*|??????????*) echo "ERROR: GENMC_JOBS must be an integer in 1..256, got '$GENMC_JOBS'." >&2; exit 2 ;;
  esac
  MAX_JOBS=$((10#$GENMC_JOBS))
  if [[ "$MAX_JOBS" -lt 1 || "$MAX_JOBS" -gt 256 ]]; then
    echo "ERROR: GENMC_JOBS must be in 1..256, got '$GENMC_JOBS'." >&2
    exit 2
  fi
fi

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
  "hot_free_magazine_dpor.c"
  "scoped_pin_cset_dpor.c"
  "stable_ref_lifecycle_dpor.c"
  "separate_lockword_evac_dpor.c"
  "active_pool_stripe_contract_dpor.c"
  "demand_trap_arm_dpor.c"
  "oom_old_escalation_dpor.c"
  "young_full_scan_flag_dpor.c"
  "old_live_verified_card_dpor.c"
  "atomic_cas_fromspace_store_dpor.c"
  "racing_pin_cset_dpor.c"
  "inline_cmpxchg_fastpath_dpor.c"
  "old_group_snap_1c_dpor.c"
  "direct_page_store_abandon_dpor.c"
  "ext_pressure_and_pin_fastpath_dpor.c"
  "young_pin_probe_dpor.c"
  "young_eager_leaf_dpor.c"
  "young_pinned_exact_trace_dpor.c"
  "recompute_perm_pin_dpor.c"
  "full_stw_cset_dekker_dpor.c"
  "lazyvals_wait_wake_dpor.c"
  "young_crdt_skip_dpor.c"
  "array_slice_queue_dpor.c"
  "unmanaged_evac_dekker_dpor.c"
)
if [[ "${#KERNELS[@]}" -eq 0 ]]; then
  echo "ERROR: KERNELS list is empty (vacuous GenMC configuration)!" >&2
  exit 1
fi

BACKEND=""
DOCKER_PLATFORM_ARGS=()
if [[ "${GENMC_BIN+x}" == "x" ]]; then
  if [[ -z "$GENMC_BIN" || ! -f "$GENMC_BIN" || ! -x "$GENMC_BIN" ]]; then
    echo "ERROR: Explicit GENMC_BIN='$GENMC_BIN' is not an executable file." >&2
    exit 2
  fi
  BACKEND="native"
else
  GENMC_BIN="$(command -v genmc 2>/dev/null || true)"
  if [[ -n "$GENMC_BIN" && -f "$GENMC_BIN" && -x "$GENMC_BIN" ]]; then
    BACKEND="native"
  elif command -v docker >/dev/null 2>&1 && docker image inspect "$GENMC_DOCKER_IMAGE" >/dev/null 2>&1; then
    BACKEND="docker"
    IMG_ARCH="$(docker image inspect --format '{{.Architecture}}' "$GENMC_DOCKER_IMAGE" 2>/dev/null || true)"
    if [[ "$IMG_ARCH" == "amd64" ]]; then
      DOCKER_PLATFORM_ARGS=(--platform linux/amd64)
    fi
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

LOG_DIR=""
DOCKER_NAME=""
DOCKER_CID=""
ACTIVE_PIDS=()
GENMC_TREE_PIDS=()
GENMC_CLEANUP_PIDS=()
CLEANUP_DONE=0

read_pid_state() {
  local p="$1"
  if [[ -r "/proc/$p/stat" ]]; then
    sed -E 's/^.*\) ([A-Za-z]).*/\1/' "/proc/$p/stat" 2>/dev/null || true
  else
    ps -o state= -p "$p" 2>/dev/null | tr -d '[:space:]' || true
  fi
}

is_pid_dead_or_zombie() {
  local p="$1"
  if ! kill -0 "$p" 2>/dev/null; then
    return 0
  fi
  local st
  st="$(read_pid_state "$p")"
  if ! kill -0 "$p" 2>/dev/null; then
    return 0
  fi
  case "$st" in
    Z*|X*) return 0 ;;
  esac
  return 1
}

wait_pid_stopped_bounded() {
  local p="$1"
  local _i st
  for _i in 1 2 3 4 5; do
    if ! kill -0 "$p" 2>/dev/null; then
      return 0
    fi
    st="$(read_pid_state "$p")"
    case "$st" in
      T*|t*|Z*|X*) return 0 ;;
    esac
    sleep 0.01 2>/dev/null || break
  done
}

freeze_and_collect_genmc_tree() {
  local p="$1"
  if kill -STOP "$p" 2>/dev/null; then
    wait_pid_stopped_bounded "$p"
  fi
  local children c
  children="$(pgrep -P "$p" 2>/dev/null || true)"
  for c in $children; do
    freeze_and_collect_genmc_tree "$c"
  done
  GENMC_TREE_PIDS+=("$p")
}

signal_genmc_tree() {
  local sig="$1"
  shift
  GENMC_TREE_PIDS=()
  local root_p
  for root_p in "$@"; do
    freeze_and_collect_genmc_tree "$root_p"
  done
  local tp
  for tp in ${GENMC_TREE_PIDS[@]+"${GENMC_TREE_PIDS[@]}"}; do
    GENMC_CLEANUP_PIDS+=("$tp")
    kill "-$sig" "$tp" 2>/dev/null || true
  done
  if [[ "$sig" != "KILL" ]]; then
    for tp in ${GENMC_TREE_PIDS[@]+"${GENMC_TREE_PIDS[@]}"}; do
      kill -CONT "$tp" 2>/dev/null || true
    done
  fi
}

cleanup_genmc() {
  [[ "$CLEANUP_DONE" -eq 1 ]] && return 0
  CLEANUP_DONE=1
  trap '' INT TERM
  trap - EXIT
  if [[ "${#ACTIVE_PIDS[@]}" -gt 0 ]]; then
    GENMC_CLEANUP_PIDS=()
    signal_genmc_tree TERM "${ACTIVE_PIDS[@]}"
    local attempt alive p
    for attempt in 1 2 3 4 5 6 7 8 9 10; do
      alive=0
      for p in ${GENMC_CLEANUP_PIDS[@]+"${GENMC_CLEANUP_PIDS[@]}"}; do
        if ! is_pid_dead_or_zombie "$p"; then
          alive=1
          break
        fi
      done
      [[ "$alive" -eq 0 ]] && break
      sleep 0.15 2>/dev/null || sleep 1
    done
    local survivors=()
    for p in ${GENMC_CLEANUP_PIDS[@]+"${GENMC_CLEANUP_PIDS[@]}"}; do
      if ! is_pid_dead_or_zombie "$p"; then
        survivors+=("$p")
      fi
    done
    if [[ "${#survivors[@]}" -gt 0 ]]; then
      signal_genmc_tree KILL "${survivors[@]}"
    fi
    wait "${ACTIVE_PIDS[@]}" 2>/dev/null || true
    ACTIVE_PIDS=()
    GENMC_CLEANUP_PIDS=()
  fi
  if [[ -n "$DOCKER_CID" ]]; then
    docker rm -f "$DOCKER_CID" >/dev/null 2>&1 || true
    DOCKER_CID=""
  fi
  if [[ -n "$DOCKER_NAME" ]]; then
    docker rm -f "$DOCKER_NAME" >/dev/null 2>&1 || true
    DOCKER_NAME=""
  fi
  if [[ -n "$LOG_DIR" ]]; then
    rm -rf "$LOG_DIR"
    LOG_DIR=""
  fi
}
trap cleanup_genmc EXIT
trap 'exit 130' INT
trap 'exit 143' TERM

mkdir -p "$ROOT/target/Debug/formal-runs"
LOG_DIR="$(mktemp -d "$ROOT/target/Debug/formal-runs/genmc_logs.XXXXXX")"
mkdir -p "$LOG_DIR/tmp_main"
export TMPDIR="$LOG_DIR/tmp_main"

if [[ "$BACKEND" == "docker" ]]; then
  DOCKER_NAME="helix_genmc_$$_${RANDOM}"
  DOCKER_CID="$(docker run -d --rm --name "$DOCKER_NAME" ${DOCKER_PLATFORM_ARGS[@]+"${DOCKER_PLATFORM_ARGS[@]}"} \
    -v "$GENMC_DIR:/work:ro" \
    -v "$ROOT/nativelib/src/main/resources/scala-native:/sn:ro" \
    "$GENMC_DOCKER_IMAGE" \
    sleep "$GENMC_DOCKER_TTL")"
fi

if [[ -z "${GENMC_JOBS:-}" ]]; then
  if [[ "$BACKEND" == "docker" ]]; then
    # Probe container effective CPUs and RAM (min of /proc/meminfo and cgroup v2/v1 limits).
    DOCKER_RES="$(docker exec "$DOCKER_CID" sh -c '
      n=$(nproc 2>/dev/null || echo 4)
      if [ -r /sys/fs/cgroup/cpu.max ]; then
        read -r q p < /sys/fs/cgroup/cpu.max 2>/dev/null || true
        if [ "${q:-max}" != "max" ] && [ "${p:-0}" -gt 0 ] 2>/dev/null; then
          c=$(( (q + p - 1) / p ))
          [ "$c" -ge 1 ] && [ "$c" -lt "$n" ] && n="$c"
        fi
      elif [ -r /sys/fs/cgroup/cpu/cpu.cfs_quota_us ] && [ -r /sys/fs/cgroup/cpu/cpu.cfs_period_us ]; then
        q=$(cat /sys/fs/cgroup/cpu/cpu.cfs_quota_us 2>/dev/null || echo -1)
        p=$(cat /sys/fs/cgroup/cpu/cpu.cfs_period_us 2>/dev/null || echo 0)
        if [ "${q:--1}" -gt 0 ] && [ "${p:-0}" -gt 0 ] 2>/dev/null; then
          c=$(( (q + p - 1) / p ))
          [ "$c" -ge 1 ] && [ "$c" -lt "$n" ] && n="$c"
        fi
      fi
      mib=0
      if [ -r /proc/meminfo ]; then
        mib=$(awk "/^MemTotal:/ { printf \"%.0f\", int(\$2 / 1024); exit }" /proc/meminfo 2>/dev/null || echo 0)
      fi
      [ "${mib:-0}" -le 0 ] 2>/dev/null && mib=2048
      for cg_f in /sys/fs/cgroup/memory.max /sys/fs/cgroup/memory/memory.limit_in_bytes; do
        if [ -r "$cg_f" ]; then
          cg_v=$(tr -d "[:space:]" < "$cg_f" 2>/dev/null || true)
          if [ -n "$cg_v" ] && [ "$cg_v" != "max" ]; then
            cg_mib=$(awk -v b="$cg_v" "BEGIN { if (b ~ /^[0-9]+$/ && (b + 0) > 0) { m = int((b + 0) / 1048576); if (m > 1073741824) m = 1073741824; printf \"%.0f\", m } else print 0 }")
            if [ "${cg_mib:-0}" -gt 0 ] && [ "$cg_mib" -lt "$mib" ] 2>/dev/null; then
              mib="$cg_mib"
            fi
          fi
        fi
      done
      gib=$(( (mib + 192) / 1024 ))
      [ "$gib" -lt 1 ] && gib=1
      echo "$n $gib"
    ' 2>/dev/null || true)"
    DOCKER_NCPU="$(awk '{print $1}' <<<"$DOCKER_RES")"
    DOCKER_MEM_GIB="$(awk '{print $2}' <<<"$DOCKER_RES")"
    case "$DOCKER_NCPU" in
      ''|*[!0-9]*)
        echo "ERROR: Failed to probe GenMC Docker container CPU count (container exited?)." >&2
        exit 1
        ;;
    esac
    case "$DOCKER_MEM_GIB" in
      ''|*[!0-9]*) DOCKER_MEM_GIB=2 ;;
    esac
    [[ "$DOCKER_NCPU" -lt 1 ]] && DOCKER_NCPU=1
    [[ "$DOCKER_MEM_GIB" -lt 1 ]] && DOCKER_MEM_GIB=1
    EFF_NCPU=$(( NCPU < DOCKER_NCPU ? NCPU : DOCKER_NCPU ))
    EFF_MEM_GIB=$(( MEM_GIB < DOCKER_MEM_GIB ? MEM_GIB : DOCKER_MEM_GIB ))
    DOCKER_GENMC_CAP=32
    if [[ "${IMG_ARCH:-}" == "amd64" && ( "$(uname -m)" == "arm64" || "$(uname -m)" == "aarch64" ) ]]; then
      # Keep cross-arch amd64-on-arm64 container emulation bounded to avoid VM thrashing.
      DOCKER_GENMC_CAP=4
    fi
    MAX_JOBS="$(helix_calc_ram_jobs "$EFF_NCPU" "$EFF_MEM_GIB" 1 "$DOCKER_GENMC_CAP")"
  else
    MAX_JOBS="$(helix_calc_ram_jobs "$NCPU" "$MEM_GIB" 1 32)"
  fi
  [[ "$MAX_JOBS" -lt 1 ]] && MAX_JOBS=1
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
  err_line="$(grep -m1 -E "$err_pat" <<<"$out" || true)"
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
  if [[ "$rc" -ne 0 ]] || ! grep -Fq "No errors were detected" <<<"$out"; then
    echo "FAIL [Gate B/${model_upper}]: $k failed under GenMC --${model} (rc=$rc)!" >&2
    echo "$out" >&2
    return 1
  fi
  local exec_count
  exec_count="$(awk '/^Number of complete executions explored:[[:space:]]*[0-9]+/ { sub(/^Number of complete executions explored:[[:space:]]*/, ""); sub(/[^0-9].*$/, ""); print; exit }' <<<"$out")"
  if [[ -z "$exec_count" || "$exec_count" -le 0 ]]; then
    echo "FAIL [Gate B/${model_upper}]: $k explored 0 complete executions (vacuous pass)!" >&2
    echo "$out" >&2
    return 1
  fi
  if grep -Fq "Warning: Unordered writes!" <<<"$out"; then
    local allow_var=""
    local allow_coh=""
    if [[ "$k" == "delta_demotion_dpor.c" ]]; then
      allow_var="(activeCardTable[0],"
      allow_coh="activeCardTable[0]:"
    elif [[ "$k" == "old_group_snap_1c_dpor.c" ]]; then
      allow_var="(cardTable[1],"
      allow_coh="cardTable[1]:"
    elif [[ "$k" == "lvb_slot_selfheal_dpor.c" || "$k" == "atomic_cas_fromspace_store_dpor.c" ]]; then
      allow_var="(heapSlot[0],"
      allow_coh="heapSlot[0]:"
    fi
    if [[ -z "$allow_var" ]] || ! awk -v allow_var="$allow_var" -v allow_coh="$allow_coh" '
      BEGIN { in_warn = 0; in_coh = 0; bad = 0; seen = 0; pairs_in_warn = 0; ev1 = ""; ev2 = ""; ok1 = 0; ok2 = 0 }
      function finish_pair() {
        if (ev1 != "" || ev2 != "") {
          if (ev1 == "" || ev2 == "" || !ok1 || !ok2) bad = 1
          else pairs_in_warn++
          ev1 = ""; ev2 = ""; ok1 = 0; ok2 = 0; in_coh = 0
        }
      }
      function finish_warn() {
        if (in_warn) {
          finish_pair()
          if (pairs_in_warn < 1) bad = 1
          pairs_in_warn = 0
          in_warn = 0
        }
      }
      /Warning: Unordered writes!/ {
        finish_warn()
        in_warn = 1; pairs_in_warn = 0; seen++
        next
      }
      /^Number of complete executions explored:/ || /^No errors were detected/ {
        finish_warn()
        next
      }
      in_warn && /^Event \([0-9]+, [0-9]+\) conflicts with event \([0-9]+, [0-9]+\) in graph:/ {
        finish_pair()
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
          in_coh = 0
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
        finish_warn()
        exit (seen > 0 && !bad) ? 0 : 1
      }
    ' <<<"$out"; then
      echo "FAIL [Gate B/${model_upper}]: $k emitted unexpected GenMC 'Warning: Unordered writes!'!" >&2
      echo "$out" >&2
      return 1
    fi
  fi
  local wall_time
  wall_time="$(awk '/^Total wall-clock time:[[:space:]]*/ { sub(/^Total wall-clock time:[[:space:]]*/, ""); print; exit }' <<<"$out")"
  local unroll_tag=""
  if [[ -n "$UNROLL_LIMIT" ]]; then
    unroll_tag=", bounded unroll=${UNROLL_LIMIT}"
  fi
  echo "  [PASS] $k -> 0 errors (${exec_count} complete ${model_upper} executions in ${wall_time:-?}${unroll_tag})"
}

# LPT (Longest-Processing-Time first) priority rank launches heavy Gate B DPOR
# proofs at t=0 across the unified cross-model worker pool while replaying
# captured slot logs in canonical Gate A -> Gate B display order.
kernel_lpt_prio() {
  case "$1" in
    forkjoin_split_dpor.c)         echo 10 ;;
    caffeine_mpsc_drain_dpor.c)    echo 11 ;;
    termination_rendezvous_dpor.c) echo 15 ;;
    workqueue_mpsc_dpor.c)         echo 18 ;;
    ttsp_target_wake_dpor.c)       echo 22 ;;
    span_ring_spmc_dpor.c)         echo 24 ;;
    span_queue_dpor.c)             echo 26 ;;
    chase_lev_chunk_dpor.c)        echo 30 ;;
    active_pool_tlab_dpor.c)       echo 32 ;;
    stw_two_cycle_wake_dpor.c)     echo 33 ;;
    worker_spin_park_dpor.c)       echo 34 ;;
    chasing_mode_dpor.c)           echo 35 ;;
    satb_ragged_handshake_dpor.c)  echo 38 ;;
    futex_sync_dpor.c)             echo 40 ;;
    two_gear_cursor_dpor.c)        echo 42 ;;
    satb_young_corun_dpor.c)       echo 43 ;;
    membarrier_handshake_dpor.c)   echo 44 ;;
    delta_demotion_dpor.c)         echo 45 ;;
    bitmap_materialize_dpor.c)     echo 46 ;;
    emergency_reserve_dpor.c)      echo 47 ;;
    assist_gate_dpor.c)            echo 48 ;;
    lvb_slot_selfheal_dpor.c)      echo 49 ;;
    vt_handle_dirty_dpor.c)        echo 50 ;;
    evac_abort_dpor.c)             echo 51 ;;
    *)                             echo 60 ;;
  esac
}

DISPLAY_KIND=()
DISPLAY_TEXT=()
TASK_CMD_STR=()
TASK_SLOT=()
SCHED_KEYS=()
SLOT_COUNT=0
TASK_COUNT=0

add_header() {
  DISPLAY_KIND+=("HDR")
  DISPLAY_TEXT+=("$1")
  SLOT_COUNT=$((SLOT_COUNT + 1))
}

register_genmc_task() {
  local prio="$1"
  shift
  local slot="$SLOT_COUNT"
  DISPLAY_KIND+=("JOB")
  DISPLAY_TEXT+=("")
  SLOT_COUNT=$((SLOT_COUNT + 1))
  local tidx="$TASK_COUNT"
  TASK_COUNT=$((TASK_COUNT + 1))
  TASK_SLOT+=("$slot")
  TASK_CMD_STR+=("$(printf '%s\x1f' "$@")")
  SCHED_KEYS+=("$(printf '%04d_%04d' "$prio" "$tidx")")
}

MODELS_JOINED="${PARSED_MODELS[*]}"
echo "=== [Layer 6] GenMC DPOR Weak-Memory Gate (backend=${BACKEND}, mem=${EFF_MEM_GIB}GiB, jobs=${MAX_JOBS}, models=${MODELS_JOINED}${UNROLL_LIMIT:+, bounded_unroll=${UNROLL_LIMIT}}) ==="
if [[ "$BACKEND" == "native" ]]; then
  "$GENMC_BIN" --version | sed 's/^/  /'
else
  docker exec "$DOCKER_CID" genmc --version | sed 's/^/  /'
fi

for model in "${PARSED_MODELS[@]}"; do
  model_upper="$(printf '%s' "$model" | tr '[:lower:]' '[:upper:]')"
  model_bias=10
  if [[ "$model" == "arm8" ]]; then
    model_bias=0
  fi
  add_header "=== [GenMC/${model_upper} Gate A] Negative Self-Tests (-DHELIX_GENMC_BROKEN_MODEL=1 MUST FAIL) ==="
  for k in "${KERNELS[@]}"; do
    if [[ "$k" == "hot_free_magazine_dpor.c" ]]; then
      # Gate A injects a non-atomic plain write racing a RMW, which triggers
      # GenMC's IPR pre-check abort before reaching the safety assertion. Gate B
      # runs with full IPR enabled and enforces zero unordered-write warnings.
      register_genmc_task 500 check_gate_a_one "$model" "$model_upper" "$k" "$k" 1 --disable-ipr -- -DHELIX_GENMC_BROKEN_MODEL=1
    else
      register_genmc_task 500 check_gate_a_one "$model" "$model_upper" "$k" "$k" 1 -- -DHELIX_GENMC_BROKEN_MODEL=1
    fi
  done
  register_genmc_task 500 check_gate_a_one "$model" "$model_upper" "delta_demotion_dpor.c (LVB promo-only)" "delta_demotion_dpor.c" 1 -- -DHELIX_GENMC_BROKEN_PROMO_MODEL=1
  register_genmc_task 500 check_gate_a_one "$model" "$model_upper" "chasing_mode_dpor.c (unlocked LeaveChasingMode race)" "chasing_mode_dpor.c" 1 --disable-ipr --disable-sr -- -DHELIX_GENMC_BROKEN_RACE_MODEL=1
  register_genmc_task 500 check_gate_a_one "$model" "$model_upper" "membarrier_handshake_dpor.c (IsAtSafepoint state-before-stackTop order)" "membarrier_handshake_dpor.c" 1 -- -DHELIX_GENMC_BROKEN_ORDER_MODEL=1
  for extra_macro in HELIX_GENMC_BROKEN_PIN_MODEL HELIX_GENMC_BROKEN_PREFWD_MODEL HELIX_GENMC_BROKEN_MIDFWD_MODEL; do
    register_genmc_task 500 check_gate_a_one "$model" "$model_upper" "satb_young_corun_dpor.c (${extra_macro})" "satb_young_corun_dpor.c" 0 -- "-D${extra_macro}=1"
  done
  if [[ "$model" == "rc11" ]]; then
    register_genmc_task 500 check_gate_a_one "$model" "$model_upper" "assist_gate_dpor.c (RC11 release/acquire SB)" "assist_gate_dpor.c" 0 -- -DHELIX_GENMC_BROKEN_ACQREL_MODEL=1
    register_genmc_task 500 check_gate_a_one "$model" "$model_upper" "satb_ragged_handshake_dpor.c (RC11 release/acquire SB)" "satb_ragged_handshake_dpor.c" 0 -- -DHELIX_GENMC_BROKEN_ACQREL_MODEL=1
    register_genmc_task 500 check_gate_a_one "$model" "$model_upper" "old_live_verified_card_dpor.c (RC11 release/acquire SB)" "old_live_verified_card_dpor.c" 0 -- -DHELIX_GENMC_BROKEN_ACQREL_MODEL=1
    register_genmc_task 500 check_gate_a_one "$model" "$model_upper" "racing_pin_cset_dpor.c (RC11 release/acquire SB)" "racing_pin_cset_dpor.c" 0 -- -DHELIX_GENMC_BROKEN_ACQREL_MODEL=1
    register_genmc_task 500 check_gate_a_one "$model" "$model_upper" "lazyvals_wait_wake_dpor.c (RC11 relaxed payload race)" "lazyvals_wait_wake_dpor.c" 0 -- -DHELIX_GENMC_BROKEN_PAYLOAD_ORDER=1
    register_genmc_task 500 check_gate_a_one "$model" "$model_upper" "young_crdt_skip_dpor.c (RC11 relaxed youngRegionBitmap order)" "young_crdt_skip_dpor.c" 0 -- -DHELIX_GENMC_BROKEN_ORDER_MODEL=1
    register_genmc_task 500 check_gate_a_one "$model" "$model_upper" "hot_free_magazine_dpor.c (RC11 relaxed PBUF_RING doorbell)" "hot_free_magazine_dpor.c" 0 -- -DHELIX_GENMC_BROKEN_DOORBELL_ORDER=1
  fi
  register_genmc_task 500 check_gate_a_one "$model" "$model_upper" "termination_rendezvous_dpor.c (relaxed workingWorkers)" "termination_rendezvous_dpor.c" 1 -- -DHELIX_GENMC_BROKEN_RELAXED_MODEL=1
  register_genmc_task 500 check_gate_a_one "$model" "$model_upper" "separate_lockword_evac_dpor.c (relaxed To-Space handoff)" "separate_lockword_evac_dpor.c" 1 -- -DHELIX_GENMC_BROKEN_RELAXED_HANDOFF=1
  register_genmc_task 500 check_gate_a_one "$model" "$model_upper" "oom_old_escalation_dpor.c (broken entryOldTarget re-check)" "oom_old_escalation_dpor.c" 1 -- -DHELIX_GENMC_BROKEN_TARGET_MODEL=1
  register_genmc_task 500 check_gate_a_one "$model" "$model_upper" "young_full_scan_flag_dpor.c (deferred skips clean full-scan card)" "young_full_scan_flag_dpor.c" 1 -- -DHELIX_GENMC_BROKEN_DEFERRED_MODEL=1
  register_genmc_task 500 check_gate_a_one "$model" "$model_upper" "old_live_verified_card_dpor.c (TOCTOU filter vs verified split)" "old_live_verified_card_dpor.c" 0 -- -DHELIX_GENMC_BROKEN_TOCTOU_MODEL=1
  register_genmc_task 500 check_gate_a_one "$model" "$model_upper" "inline_cmpxchg_fastpath_dpor.c (missing fastL card mark)" "inline_cmpxchg_fastpath_dpor.c" 1 -- -DHELIX_GENMC_BROKEN_NOCARD_MODEL=1
  register_genmc_task 500 check_gate_a_one "$model" "$model_upper" "old_group_snap_1c_dpor.c (Phase 4.3 late copy vs prune race)" "old_group_snap_1c_dpor.c" 1 -- -DHELIX_GENMC_BROKEN_LATE_RACE_MODEL=1
  register_genmc_task 500 check_gate_a_one "$model" "$model_upper" "young_pin_probe_dpor.c (relaxed Dekker transientPin vs csetTable)" "young_pin_probe_dpor.c" 1 -- -DHELIX_GENMC_BROKEN_DEKKER_MODEL=1
  register_genmc_task 500 check_gate_a_one "$model" "$model_upper" "young_pin_probe_dpor.c (missing LEAF WeakRef CAS latch)" "young_pin_probe_dpor.c" 1 -- -DHELIX_GENMC_BROKEN_LEAF_WEAK_LATCH=1
  register_genmc_task 500 check_gate_a_one "$model" "$model_upper" "young_eager_leaf_dpor.c (relaxed Dekker cont-region pin vs csetTable)" "young_eager_leaf_dpor.c" 1 -- -DHELIX_GENMC_BROKEN_DEKKER_MODEL=1
  register_genmc_task 500 check_gate_a_one "$model" "$model_upper" "young_eager_leaf_dpor.c (pin_raw_ptr Humongous fast path bypassing Dekker)" "young_eager_leaf_dpor.c" 1 -- -DHELIX_GENMC_BROKEN_PIN_RAW_MODEL=1
  register_genmc_task 500 check_gate_a_one "$model" "$model_upper" "young_pinned_exact_trace_dpor.c (relaxed Dekker non-leaf pin_scoped vs csetTable)" "young_pinned_exact_trace_dpor.c" 1 -- -DHELIX_GENMC_BROKEN_DEKKER_MODEL=1
  register_genmc_task 500 check_gate_a_one "$model" "$model_upper" "young_pinned_exact_trace_dpor.c (missing CAS latch & Phase F2a late rescue)" "young_pinned_exact_trace_dpor.c" 1 -- -DHELIX_GENMC_BROKEN_LATE_RESCUE_MODEL=1
  register_genmc_task 500 check_gate_a_one "$model" "$model_upper" "young_pinned_exact_trace_dpor.c (missing WeakRef transientPin CAS latch)" "young_pinned_exact_trace_dpor.c" 1 -- -DHELIX_GENMC_BROKEN_WEAK_LATCH_MODEL=1
  register_genmc_task 500 check_gate_a_one "$model" "$model_upper" "young_pinned_exact_trace_dpor.c (post-disarm cyclePinYoung leak onto tenured OLD)" "young_pinned_exact_trace_dpor.c" 1 -- -DHELIX_GENMC_BROKEN_OLD_TENURE_PIN_LEAK=1
  register_genmc_task 500 check_gate_a_one "$model" "$model_upper" "young_pinned_exact_trace_dpor.c (early specialObjects prune before Phase F2a)" "young_pinned_exact_trace_dpor.c" 1 -- -DHELIX_GENMC_BROKEN_EARLY_SPECIAL_PRUNE=1
  register_genmc_task 500 check_gate_a_one "$model" "$model_upper" "full_stw_cset_dekker_dpor.c (missing Full-STW Unmanaged evac exclusion)" "full_stw_cset_dekker_dpor.c" 1 -- -DHELIX_GENMC_BROKEN_EVAC_EXCLUSION=1
  register_genmc_task 500 check_gate_a_one "$model" "$model_upper" "full_stw_cset_dekker_dpor.c (missing Full-STW pin-gate reader drain)" "full_stw_cset_dekker_dpor.c" 1 -- -DHELIX_GENMC_BROKEN_GATE_DRAIN=1
  register_genmc_task 500 check_gate_a_one "$model" "$model_upper" "array_slice_queue_dpor.c (reversed sliceCount -> overflowCount publication)" "array_slice_queue_dpor.c" 1 -- -DHELIX_GENMC_BROKEN_OVERFLOW_ORDER=1

  add_header "=== [GenMC/${model_upper} Gate B] Production Helix C11 Exhaustive Verification ==="
  for k in "${KERNELS[@]}"; do
    kprio="$(kernel_lpt_prio "$k")"
    register_genmc_task "$(( kprio * 2 + (model_bias > 0 ? 1 : 0) ))" check_gate_b_one "$model" "$model_upper" "$k"
  done
done

if [[ "$TASK_COUNT" -le 0 ]]; then
  echo "ERROR: zero GenMC tasks scheduled (vacuous configuration)!" >&2
  exit 1
fi

SORTED_KEYS=()
while IFS= read -r line; do
  [[ -n "$line" ]] && SORTED_KEYS+=("$line")
done < <(printf '%s\n' ${SCHED_KEYS[@]+"${SCHED_KEYS[@]}"} | LC_ALL=C sort)

if [[ "${#SORTED_KEYS[@]}" -ne "$TASK_COUNT" ]]; then
  echo "ERROR: GenMC schedule sort count mismatch (${#SORTED_KEYS[@]} != ${TASK_COUNT})!" >&2
  exit 1
fi

ACTIVE_SLOTS=()
NEXT_KEY_IDX=0
FINISHED_TASKS=0
FAIL=0

while [[ "$FINISHED_TASKS" -lt "$TASK_COUNT" ]]; do
  while [[ "$NEXT_KEY_IDX" -lt "$TASK_COUNT" && "${#ACTIVE_PIDS[@]}" -lt "$MAX_JOBS" ]]; do
    key="${SORTED_KEYS[$NEXT_KEY_IDX]}"
    NEXT_KEY_IDX=$((NEXT_KEY_IDX + 1))
    t_oct="${key#*_}"
    tidx=$((10#$t_oct))
    slot="${TASK_SLOT[$tidx]}"
    raw_cmd="${TASK_CMD_STR[$tidx]}"
    cmd_arr=()
    while IFS= read -r -d $'\x1f' tok; do
      cmd_arr+=("$tok")
    done < <(printf '%s' "$raw_cmd")
    log_file="$LOG_DIR/slot_${slot}.log"
    rc_file="$LOG_DIR/rc_${slot}"
    rm -f "$rc_file" "${rc_file}.tmp"
    (
      set +e
      jrc=1
      inner_pid=""
      publish_genmc_rc() {
        printf '%s\n' "$jrc" > "${rc_file}.tmp" 2>/dev/null && \
          mv -f "${rc_file}.tmp" "$rc_file" 2>/dev/null || true
      }
      on_genmc_term() {
        jrc=143
        if [[ -n "$inner_pid" ]]; then
          signal_genmc_tree TERM "$inner_pid"
          wait "$inner_pid" 2>/dev/null || true
        fi
        exit 143
      }
      trap publish_genmc_rc EXIT
      trap on_genmc_term TERM
      ( set -e; GENMC_JOB_ID="${tidx}_${slot}" "${cmd_arr[@]}" ) &
      inner_pid="$!"
      wait "$inner_pid"
      jrc=$?
      exit "$jrc"
    ) >"$log_file" 2>&1 &
    ACTIVE_PIDS+=("$!")
    ACTIVE_SLOTS+=("$slot")
  done

  rem_pids=()
  rem_slots=()
  reaped=0
  for ((ai = 0; ai < ${#ACTIVE_PIDS[@]}; ai++)); do
    pid="${ACTIVE_PIDS[$ai]}"
    slot="${ACTIVE_SLOTS[$ai]}"
    rc_file="$LOG_DIR/rc_${slot}"
    if [[ -f "$rc_file" ]] || is_pid_dead_or_zombie "$pid"; then
      set +e
      wait "$pid" 2>/dev/null
      wrc=$?
      set -e
      if [[ -f "$rc_file" ]]; then
        jrc="$(cat "$rc_file" 2>/dev/null || echo 1)"
      else
        jrc=$(( wrc != 0 ? wrc : 1 ))
      fi
      if [[ "$jrc" != "0" ]]; then
        FAIL=1
      fi
      FINISHED_TASKS=$((FINISHED_TASKS + 1))
      reaped=1
    else
      rem_pids+=("$pid")
      rem_slots+=("$slot")
    fi
  done
  ACTIVE_PIDS=(${rem_pids[@]+"${rem_pids[@]}"})
  ACTIVE_SLOTS=(${rem_slots[@]+"${rem_slots[@]}"})
  if [[ "$reaped" -eq 0 && "$FINISHED_TASKS" -lt "$TASK_COUNT" ]]; then
    sleep 0.05 2>/dev/null || sleep 1
  fi
done

for ((s = 0; s < SLOT_COUNT; s++)); do
  if [[ "${DISPLAY_KIND[$s]}" == "HDR" ]]; then
    echo ""
    echo "${DISPLAY_TEXT[$s]}"
  elif [[ -f "$LOG_DIR/slot_${s}.log" ]]; then
    cat "$LOG_DIR/slot_${s}.log"
  else
    echo "FAIL [GenMC]: missing output log for slot ${s}!" >&2
    FAIL=1
  fi
done

if [[ "$FAIL" -ne 0 || "$FINISHED_TASKS" -ne "$TASK_COUNT" ]]; then
  exit 1
fi

echo ""
if [[ -n "$UNROLL_LIMIT" ]]; then
  echo "ALL HELIX GC LAYER-6 GENMC (${MODELS_JOINED}, BOUNDED UNROLL=${UNROLL_LIMIT}) DPOR WEAK-MEMORY GATES PASSED."
else
  echo "ALL HELIX GC LAYER-6 GENMC (${MODELS_JOINED}) DPOR WEAK-MEMORY GATES PASSED."
fi

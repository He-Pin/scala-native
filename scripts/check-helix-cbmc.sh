#!/usr/bin/env bash
set -euo pipefail

# =============================================================================
# Helix GC Zero-Drift CBMC Gate (Bit-Precise Real-C Model Checking)
# =============================================================================
# Directly verifies real production C11 files (`HelixGrouping.c`,
# `HelixAssist.c`, `HelixPolicy.c`, `HelixMemoryControl.c`, `HelixBackingStore.c`,
# `HelixPlatformPolicy.c`, `HelixFramePacing.c`, plus direct-header proofs over
# `HelixSimd.h`, `HelixFreqSketch.h`, `HelixDecayWheel.h`, `HelixBitmap.h`,
# `HelixCompressedRefs.h`, `HelixRegion.h`, and `HelixObject.h`) without
# hand-copied mirror models:
#   - Gate A (Negative Self-Test): `-DHELIX_CBMC_BROKEN_MODEL=1` MUST fail with
#     `VERIFICATION FAILED` on an assertion (never an unwinding error).
#   - Gate B (Production Proofs): MUST pass with `VERIFICATION SUCCESSFUL`
#     under `--bounds-check --pointer-check --signed-overflow-check
#     --undefined-shift-check`.

unset RUN_DIR
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
CBMC_DIR="$ROOT/nativelib/src/test/formal/helix/cbmc"
HELIX_DIR="$ROOT/nativelib/src/main/resources/scala-native/gc/helix"
REQUIRE_CBMC="${REQUIRE_CBMC:-${REQUIRE_ALL_FORMAL:-0}}"
case "$REQUIRE_CBMC" in
  0|1) ;;
  *) echo "ERROR: REQUIRE_CBMC/REQUIRE_ALL_FORMAL must be 0 or 1, got '$REQUIRE_CBMC'." >&2; exit 2 ;;
esac

SHARD_SPEC="${CBMC_SHARD:-}"
FILTER_SPEC="${CBMC_FILTER:-}"
LIST_SHARDS=0
while [[ $# -gt 0 ]]; do
  case "$1" in
    --shard)
      if [[ $# -lt 2 ]]; then
        echo "ERROR: --shard requires an argument of the form i/N (e.g. 1/2)." >&2
        exit 2
      fi
      SHARD_SPEC="$2"
      shift 2
      ;;
    --shard=*)
      SHARD_SPEC="${1#--shard=}"
      shift
      ;;
    --filter)
      if [[ $# -lt 2 || -z "$2" ]]; then
        echo "ERROR: --filter requires a non-empty case/harness substring (e.g. ElasticPacing)." >&2
        exit 2
      fi
      FILTER_SPEC="$2"
      shift 2
      ;;
    --filter=*)
      FILTER_SPEC="${1#--filter=}"
      if [[ -z "$FILTER_SPEC" ]]; then
        echo "ERROR: --filter requires a non-empty case/harness substring." >&2
        exit 2
      fi
      shift
      ;;
    --list-shards)
      LIST_SHARDS=1
      shift
      ;;
    -h|--help)
      cat <<'EOF'
Usage: scripts/check-helix-cbmc.sh [--shard i/N] [--filter SUBSTR] [--list-shards]

Options & Environment Variables:
  --shard i/N, CBMC_SHARD=i/N      Run load-balanced shard i of N (1 <= i <= N).
                                   Adjacent heavy/light proofs are round-robin
                                   split across shards after priority sorting.
  --filter SUBSTR, CBMC_FILTER=... Run only cases whose name or harness matches
                                   SUBSTR (case-insensitive, e.g. ElasticPacing).
  --list-shards                    Print cases assigned to the selected shard/filter and exit 0.
  CBMC_JOBS=<1..256>               Max concurrent CBMC jobs.
  CBMC_HEAVY_JOBS=<1..256>         Max concurrent heavy SAT jobs.
  REQUIRE_CBMC=1                   Fail closed if cbmc is not installed.
EOF
      exit 0
      ;;
    *)
      echo "ERROR: Unknown argument '$1' (expected --shard i/N, --filter SUBSTR, --list-shards, or --help)." >&2
      exit 2
      ;;
  esac
done

SHARD_ACTIVE=0
SHARD_INDEX=1
SHARD_TOTAL=1
if [[ -n "$SHARD_SPEC" ]]; then
  case "$SHARD_SPEC" in
    */*/*)
      echo "ERROR: CBMC_SHARD must be in i/N format (1 <= i <= N), got '$SHARD_SPEC'." >&2
      exit 2
      ;;
    */*)
      raw_idx="${SHARD_SPEC%%/*}"
      raw_tot="${SHARD_SPEC#*/}"
      case "$raw_idx" in
        ''|*[!0-9]*|??????????*)
          echo "ERROR: CBMC_SHARD index must be an integer in 1..256, got '$SHARD_SPEC'." >&2
          exit 2
          ;;
      esac
      case "$raw_tot" in
        ''|*[!0-9]*|??????????*)
          echo "ERROR: CBMC_SHARD total must be an integer in 1..256, got '$SHARD_SPEC'." >&2
          exit 2
          ;;
      esac
      SHARD_INDEX=$((10#$raw_idx))
      SHARD_TOTAL=$((10#$raw_tot))
      if [[ "$SHARD_TOTAL" -lt 1 || "$SHARD_TOTAL" -gt 256 || "$SHARD_INDEX" -lt 1 || "$SHARD_INDEX" -gt "$SHARD_TOTAL" ]]; then
        echo "ERROR: CBMC_SHARD must satisfy 1 <= i <= N <= 256, got '$SHARD_SPEC'." >&2
        exit 2
      fi
      SHARD_ACTIVE=1
      ;;
    *)
      echo "ERROR: CBMC_SHARD must be in i/N format (1 <= i <= N), got '$SHARD_SPEC'." >&2
      exit 2
      ;;
  esac
fi

source "$ROOT/scripts/helix-host-resources.sh"

NCPU="$(helix_detect_effective_cpus)"
PCORES="$(helix_detect_perf_cores "$NCPU")"
MEM_GIB="$(helix_detect_effective_mem_gib)"

# Validate job overrides upfront (even when CBMC is skipped in optional mode).
if [[ "${CBMC_JOBS+x}" == "x" ]]; then
  case "$CBMC_JOBS" in
    ''|*[!0-9]*|??????????*) echo "ERROR: CBMC_JOBS must be an integer in 1..256, got '$CBMC_JOBS'." >&2; exit 2 ;;
  esac
  MAX_JOBS=$((10#$CBMC_JOBS))
  if [[ "$MAX_JOBS" -lt 1 || "$MAX_JOBS" -gt 256 ]]; then
    echo "ERROR: CBMC_JOBS must be in 1..256, got '$CBMC_JOBS'." >&2
    exit 2
  fi
else
  if [[ "$MEM_GIB" -le 4 ]]; then
    MEM_CAP_JOBS=1
  elif [[ "$MEM_GIB" -le 8 ]]; then
    MEM_CAP_JOBS=2
  elif [[ "$MEM_GIB" -le 16 ]]; then
    MEM_CAP_JOBS=4
  else
    MEM_CAP_JOBS=$(( MEM_GIB / 4 ))
    [[ "$MEM_CAP_JOBS" -lt 4 ]] && MEM_CAP_JOBS=4
  fi
  MAX_JOBS="$NCPU"
  [[ "$MAX_JOBS" -gt "$MEM_CAP_JOBS" ]] && MAX_JOBS="$MEM_CAP_JOBS"
  [[ "$MAX_JOBS" -gt 64 ]] && MAX_JOBS=64
  [[ "$MAX_JOBS" -lt 1 ]] && MAX_JOBS=1
fi

if [[ "${CBMC_HEAVY_JOBS+x}" == "x" ]]; then
  case "$CBMC_HEAVY_JOBS" in
    ''|*[!0-9]*|??????????*) echo "ERROR: CBMC_HEAVY_JOBS must be an integer in 1..256, got '$CBMC_HEAVY_JOBS'." >&2; exit 2 ;;
  esac
  MAX_HEAVY_JOBS=$((10#$CBMC_HEAVY_JOBS))
  if [[ "$MAX_HEAVY_JOBS" -lt 1 || "$MAX_HEAVY_JOBS" -gt 256 ]]; then
    echo "ERROR: CBMC_HEAVY_JOBS must be in 1..256, got '$CBMC_HEAVY_JOBS'." >&2
    exit 2
  fi
  [[ "$MAX_HEAVY_JOBS" -gt "$MAX_JOBS" ]] && MAX_HEAVY_JOBS="$MAX_JOBS"
else
  # Conservative RAM-first heavy semaphore so small-RAM CI runners (7-8 GiB -> 1)
  # and 16 GiB laptops (-> 2) never trigger swap thrashing under concurrent SAT.
  if [[ "$MEM_GIB" -le 12 ]]; then
    HEAVY_BY_MEM=1
  else
    HEAVY_BY_MEM=$(( MEM_GIB / 8 ))
    [[ "$HEAVY_BY_MEM" -lt 1 ]] && HEAVY_BY_MEM=1
  fi
  MAX_HEAVY_JOBS="$PCORES"
  [[ "$MAX_HEAVY_JOBS" -gt "$HEAVY_BY_MEM" ]] && MAX_HEAVY_JOBS="$HEAVY_BY_MEM"
  [[ "$MAX_HEAVY_JOBS" -gt "$MAX_JOBS" ]] && MAX_HEAVY_JOBS="$MAX_JOBS"
  [[ "$MAX_HEAVY_JOBS" -gt 32 ]] && MAX_HEAVY_JOBS=32
  [[ "$MAX_HEAVY_JOBS" -lt 1 ]] && MAX_HEAVY_JOBS=1
fi

if [[ "$LIST_SHARDS" -eq 0 ]]; then
  if [[ "${CBMC_BIN+x}" == "x" ]]; then
    if [[ -z "$CBMC_BIN" || ! -f "$CBMC_BIN" || ! -x "$CBMC_BIN" ]]; then
      echo "ERROR: Explicit CBMC_BIN='$CBMC_BIN' is not an executable file." >&2
      exit 2
    fi
  else
    CBMC_BIN="$(command -v cbmc 2>/dev/null || true)"
  fi
  if [[ -z "$CBMC_BIN" || ! -f "$CBMC_BIN" || ! -x "$CBMC_BIN" ]]; then
    if [[ "$REQUIRE_CBMC" == "1" ]]; then
      echo "ERROR: cbmc not found (install via 'brew install cbmc' or set CBMC_BIN)." >&2
      exit 1
    fi
    echo "=== [CBMC Gate] Optional — Not Installed (skip; set REQUIRE_CBMC=1 to fail-closed) ==="
    exit 0
  fi
else
  CBMC_BIN="${CBMC_BIN:-cbmc}"
fi

LOG_DIR=""
ACTIVE_PIDS=()
CBMC_TREE_PIDS=()
CBMC_CLEANUP_PIDS=()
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

freeze_and_collect_cbmc_tree() {
  local p="$1"
  if kill -STOP "$p" 2>/dev/null; then
    wait_pid_stopped_bounded "$p"
  fi
  local children c
  children="$(pgrep -P "$p" 2>/dev/null || true)"
  for c in $children; do
    freeze_and_collect_cbmc_tree "$c"
  done
  CBMC_TREE_PIDS+=("$p")
}

signal_cbmc_tree() {
  local sig="$1"
  shift
  CBMC_TREE_PIDS=()
  local root_p
  for root_p in "$@"; do
    freeze_and_collect_cbmc_tree "$root_p"
  done
  local tp
  for tp in ${CBMC_TREE_PIDS[@]+"${CBMC_TREE_PIDS[@]}"}; do
    CBMC_CLEANUP_PIDS+=("$tp")
    kill "-$sig" "$tp" 2>/dev/null || true
  done
  if [[ "$sig" != "KILL" ]]; then
    for tp in ${CBMC_TREE_PIDS[@]+"${CBMC_TREE_PIDS[@]}"}; do
      kill -CONT "$tp" 2>/dev/null || true
    done
  fi
}

cleanup_cbmc() {
  [[ "$CLEANUP_DONE" -eq 1 ]] && return 0
  CLEANUP_DONE=1
  trap '' INT TERM
  trap - EXIT
  if [[ ${#ACTIVE_PIDS[@]} -gt 0 ]]; then
    CBMC_CLEANUP_PIDS=()
    signal_cbmc_tree TERM "${ACTIVE_PIDS[@]}"
    local attempt alive p
    for attempt in 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15; do
      alive=0
      for p in ${CBMC_CLEANUP_PIDS[@]+"${CBMC_CLEANUP_PIDS[@]}"}; do
        if ! is_pid_dead_or_zombie "$p"; then
          alive=1
          break
        fi
      done
      [[ "$alive" -eq 0 ]] && break
      sleep 0.15 2>/dev/null || sleep 1
    done
    local survivors=()
    for p in ${CBMC_CLEANUP_PIDS[@]+"${CBMC_CLEANUP_PIDS[@]}"}; do
      if ! is_pid_dead_or_zombie "$p"; then
        survivors+=("$p")
      fi
    done
    if [[ ${#survivors[@]} -gt 0 ]]; then
      signal_cbmc_tree KILL "${survivors[@]}"
    fi
    wait "${ACTIVE_PIDS[@]}" 2>/dev/null || true
    ACTIVE_PIDS=()
    CBMC_CLEANUP_PIDS=()
  fi
  if [[ -n "$LOG_DIR" ]]; then
    rm -rf "$LOG_DIR"
    LOG_DIR=""
  fi
}
trap cleanup_cbmc EXIT
trap 'exit 130' INT
trap 'exit 143' TERM

mkdir -p "$ROOT/target/Debug/formal-runs"
LOG_DIR="$(mktemp -d "$ROOT/target/Debug/formal-runs/cbmc_logs.XXXXXX")"
mkdir -p "$LOG_DIR/tmp_main"
export TMPDIR="$LOG_DIR/tmp_main"

LINUX_32BIT_ASM_INC=()
if [[ "$(uname -s)" == "Linux" && ! -d /usr/include/asm && ! -d /usr/include/i386-linux-gnu/asm && -d /usr/include/x86_64-linux-gnu/asm ]]; then
  mkdir -p "$LOG_DIR/inc32"
  ln -sfn /usr/include/x86_64-linux-gnu/asm "$LOG_DIR/inc32/asm"
  LINUX_32BIT_ASM_INC=("-I$LOG_DIR/inc32")
fi

SOLVER_FLAGS=()
if [[ "$LIST_SHARDS" -eq 0 ]]; then
  probe_c="$LOG_DIR/solver_probe.c"
  printf 'int main(void) { return 0; }\n' > "$probe_c"
  probe_out="$("$CBMC_BIN" --sat-solver cadical "$probe_c" 2>&1 || true)"
  if grep -Fq "VERIFICATION SUCCESSFUL" <<<"$probe_out" && \
     ! grep -Fiq "not available" <<<"$probe_out"; then
    SOLVER_FLAGS+=(--sat-solver cadical)
  elif command -v cadical >/dev/null 2>&1; then
    SOLVER_FLAGS+=(--external-sat-solver cadical)
    # External SAT solver keeps both parent cbmc (~1.2 GiB) and child cadical
    # (~2.3 GiB) resident concurrently; tighten auto heavy semaphore to prevent
    # swap thrashing unless the caller explicitly set CBMC_HEAVY_JOBS.
    if [[ "${CBMC_HEAVY_JOBS+x}" != "x" ]]; then
      EXT_HEAVY_BY_MEM=$(( MEM_GIB / 10 ))
      [[ "$EXT_HEAVY_BY_MEM" -lt 1 ]] && EXT_HEAVY_BY_MEM=1
      [[ "$MAX_HEAVY_JOBS" -gt "$EXT_HEAVY_BY_MEM" ]] && MAX_HEAVY_JOBS="$EXT_HEAVY_BY_MEM"
    fi
  fi
  rm -f "$probe_c"
fi

COMMON_FLAGS=(
  ${SOLVER_FLAGS[@]+"${SOLVER_FLAGS[@]}"}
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
  ${LINUX_32BIT_ASM_INC[@]+"${LINUX_32BIT_ASM_INC[@]}"}
  "-I$CBMC_DIR"
  "-I$ROOT/nativelib/src/main/resources/scala-native"
  "-I$ROOT/nativelib/src/main/resources/scala-native/gc"
  "-I$HELIX_DIR"
)

CASE_NAMES=()
CASE_HARNESS=()
CASE_UNWIND=()
CASE_EXTRA_STR=()
CASE_PRIO=()
CASE_HEAVY=()
CASE_IDX=0

register_case() {
  local prio="$1"
  local heavy="$2"
  local name="$3"
  local harness="$4"
  local extra_unwind="$5"
  shift 5
  CASE_PRIO+=("$prio")
  CASE_HEAVY+=("$heavy")
  CASE_NAMES+=("$name")
  CASE_HARNESS+=("$harness")
  CASE_UNWIND+=("$extra_unwind")
  if [[ $# -gt 0 ]]; then
    CASE_EXTRA_STR+=("$(printf '%s\x1f' "$@")")
  else
    CASE_EXTRA_STR+=("")
  fi
  CASE_IDX=$((CASE_IDX + 1))
}

run_case_gate() {
  local gate="$1"
  local idx="$2"
  local name="${CASE_NAMES[$idx]}"
  local harness="${CASE_HARNESS[$idx]}"
  local extra_unwind="${CASE_UNWIND[$idx]}"
  local raw_extra="${CASE_EXTRA_STR[$idx]}"
  local extra_defs=()
  if [[ -n "$raw_extra" ]]; then
    while IFS= read -r -d $'\x1f' tok; do
      extra_defs+=("$tok")
    done < <(printf '%s' "$raw_extra")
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
        --32|--64|--no-array-field-sensitivity|--drop-unused-functions|--z3) ;;
        --arch|--sat-solver|--external-sat-solver|--unwind) skip_next=1 ;;
        *) clang_defs+=("$d") ;;
      esac
    done
  fi

  local job_tmp="$LOG_DIR/tmp_${idx}_${gate}"
  mkdir -p "$job_tmp"
  export TMPDIR="$job_tmp"

  if [[ "$gate" == "A" ]]; then
    set +e
    local neg_out
    neg_out="$("$CBMC_BIN" "${COMMON_FLAGS[@]}" --stop-on-fail ${cbmc_extra[@]+"${cbmc_extra[@]}"} -DHELIX_CBMC_BROKEN_MODEL=1 "$CBMC_DIR/$harness" 2>&1)"
    local neg_rc=$?
    set -e
    if [[ "$neg_rc" -eq 0 ]] || ! grep -Fq "VERIFICATION FAILED" <<<"$neg_out" || \
       ! awk -v h="$harness" '
         { sub(/\r$/, "") }
         /^Violated property:/ { vp = 1; line_after = 0; file_ok = 0; next }
         vp == 1 {
           line_after++
           if (line_after == 1) {
             if (index($0, "/" h " ") > 0 || index($0, "file " h " ") > 0) file_ok = 1
           } else if (line_after == 2) {
             if ($0 ~ /^[[:space:]]+unwinding assertion([[:space:]]|$)/) { bad_unwind = 1 }
             else if (file_ok && $0 ~ /^[[:space:]]+assertion([[:space:]]|$)/) { good_assert = 1 }
             vp = 0
           }
           next
         }
         /unwinding assertion.*: FAILURE/ { bad_unwind = 1 }
         END { exit (good_assert && !bad_unwind) ? 0 : 1 }
       ' <<<"$neg_out"; then
      echo "FAIL [CBMC Gate A]: $name broken model did NOT fail a target assertion cleanly (rc=$neg_rc)!" >&2
      echo "$neg_out" | tail -n 30 >&2
      return 1
    fi
    echo "  [Gate A Self-Test PASS] $name -> rejected broken model (VERIFICATION FAILED)"
  else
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
    local pos_out
    pos_out="$("$CBMC_BIN" "${COMMON_FLAGS[@]}" ${cbmc_extra[@]+"${cbmc_extra[@]}"} "$CBMC_DIR/$harness" 2>&1)"
    local pos_rc=$?
    set -e
    if [[ "$pos_rc" -ne 0 ]] || ! grep -Fq "VERIFICATION SUCCESSFUL" <<<"$pos_out"; then
      echo "FAIL [CBMC Gate B]: $name production proof failed (rc=$pos_rc)!" >&2
      echo "$pos_out" | tail -n 40 >&2
      return 1
    fi
    echo "  [Gate B PASS] $name -> VERIFICATION SUCCESSFUL"
  fi
}

SIMD_UNWIND="HelixSimd_SnapDirtyMask64.0:66,HelixSimd_DeltaDirtyMask64.0:66,HelixSimd_MergeCardLine64.0:66,HelixSimd_ClearSnapAndExtractDirty64.0:66,HelixSimd_SpanPopcount16.0:18,HelixSimd_InHeapMask16Compressed.0:18,HelixSimd_FilterHeapRefs16Compressed.0:18,HelixSimd_FilterHeapRefs8.0:10,HelixSimd_DeadAllocMask8.0:10,HelixSimd_IntersectBitmap8STW.0:10,HelixSwar_InHeapMask8.0:10,HelixSimd_XorDiffOr64.0:13,refPopcount8.0:10,refPopcount64.0:66,main.0:18,main.1:18,main.2:18,main.3:18,main.4:13,main.5:13,main.6:10,main.7:10,main.8:10,main.9:10,main.10:7,main.11:7"
POLICY_CORE_UNWIND="HelixPolicy_ResolveNumaConfig.0:18,HelixPolicy_ResolveNumaConfig.1:18,HelixPolicy_ResolveNumaConfig.2:18,HelixPolicy_ResolveNumaConfig.3:18,helix_span_eq_ci.0:18,helix_parse_u32_tok.0:12,HelixPolicy_ChooseNumaBlockShiftForHeap.0:16"
SKETCH_UNWIND="refPopcount8.0:10"
DECAY_CORE_UNWIND="HelixDecayWheel_Init.0:4,HelixDecayWheel_Init.1:130,HelixDecayWheel_Init.2:5,HelixDecayWheel_NextExpirationDelayNs.0:4,HelixDecayWheel_NextExpirationDelayNs.1:4,refFindNextCyclic.0:65,refCyclicRangeMask.0:65"
DECAY_M2_UNWIND="HelixDecayWheel_Init.0:4,HelixDecayWheel_Init.1:130,HelixDecayWheel_Init.2:4,HelixDecayWheel_Advance.0:4,HelixDecayWheel_Advance.1:2,HelixDecayWheel_Advance.2:2"
DECAY_M3_UNWIND="HelixDecayWheel_Init.0:4,HelixDecayWheel_Init.1:130,HelixDecayWheel_Init.2:3,HelixDecayWheel_Advance.0:2,HelixDecayWheel_Advance.1:2,HelixDecayWheel_Advance.2:4,HelixDecayWheel_NextExpirationDelayNs.0:4,HelixDecayWheel_NextExpirationDelayNs.1:4"
MEMCTL_UNWIND="mcFindNewline.0:36,mcBytesEq.0:18,HelixMemoryControl_ParseCgroupV2InactiveFile.0:6,HelixMemoryControl_ParseCgroupV2InactiveFile.1:6,HelixMemoryControl_ParseLinuxProcStatSteal.0:10,mcParseU64Span.0:10,mcParseU64Span.1:10,mcParseI64Span.0:10"
PSI_UNWIND="mcFindNewline.0:42,mcBytesEq.0:10,mcParseU64Span.0:8,mcParseU64Span.1:8,mcParsePsiPercentToPermille.0:8,mcParsePsiPercentToPermille.1:8,mcParseLinuxPsiLine.0:6,mcParseLinuxPsiLine.1:12,mcParseLinuxPsiLine.2:6,HelixMemoryControl_ParseLinuxPsi.0:4"
ELASTIC_UNWIND="HelixPolicy_Isqrt64.0:33,HelixPolicy_AlignMonotonicDeadlineNs.0:13"
ELASTIC_32_UNWIND="HelixPolicy_Isqrt64.0:33,HelixPolicy_AlignMonotonicDeadlineNs.0:13,helixMulDiv64ExactLtDenom.0:65"

SUB2G_GROUPING_UNWIND="main.0:12,main.1:12,main.2:12,main.3:12,main.4:12,HelixGrouping_ConstructGroups.0:12,HelixGrouping_ConstructGroups.1:12,HelixGrouping_ConstructGroups.2:12,HelixGrouping_ConstructGroups.3:12,HelixGrouping_ConstructGroups.4:12,HelixGrouping_ConstructGroups.5:12,HelixGrouping_ConstructGroups.6:12,HelixGrouping_ConstructGroups.7:12"

register_case 22 1 "HelixGrouping (256MiB strict cap & stale groupId)" "cbmc_grouping_harness.c" "" --drop-unused-functions
register_case 24 1 "HelixGrouping --32 (32-bit 256MiB cap & totalHeap uint64)" "cbmc_grouping_harness.c" "" --drop-unused-functions --32 --arch i386
register_case 25 1 "HelixGrouping (<2GiB continuous proportional 12.5% cap)" "cbmc_grouping_harness.c" "$SUB2G_GROUPING_UNWIND" --drop-unused-functions -DHELIX_CBMC_SUB2G_MODEL=1
register_case 26 1 "HelixGrouping --32 (<2GiB continuous proportional 12.5% cap)" "cbmc_grouping_harness.c" "$SUB2G_GROUPING_UNWIND" --drop-unused-functions -DHELIX_CBMC_SUB2G_MODEL=1 --32 --arch i386
register_case 28 1 "HelixGrouping (4x Medium Super-Region atomicity & pin closure)" "cbmc_grouping_harness.c" "" --drop-unused-functions -DHELIX_CBMC_SUPER_MODEL=1
register_case 18 0 "HelixGrouping (trackedRegionSortKey 64-bit total-order isomorphism)" "cbmc_grouping_harness.c" "" --drop-unused-functions -DHELIX_CBMC_SORT_KEY_MODEL=1
register_case 35 0 "HelixGrouping --32 (trackedRegionSortKey 32-bit total-order isomorphism)" "cbmc_grouping_harness.c" "" --drop-unused-functions -DHELIX_CBMC_SORT_KEY_MODEL=1 --32 --arch i386
register_case 30 1 "HelixAssist (Young CSet/Reserve/OldTrigger)" "cbmc_assist_budget_harness.c" "" --drop-unused-functions
register_case 32 1 "HelixAssist --32 (32-bit Young CSet/Reserve/OldTrigger)" "cbmc_assist_budget_harness.c" "" --drop-unused-functions --32 --arch i386
register_case 42 0 "HelixLiveBytesCache --64 (64-slot collision & u32 wraparound)" "cbmc_assist_budget_harness.c" "" --drop-unused-functions -DHELIX_CBMC_LIVE_CACHE_MODEL=1
register_case 44 0 "HelixLiveBytesCache --32 (8-slot collision & u32 wraparound)" "cbmc_assist_budget_harness.c" "" --drop-unused-functions -DHELIX_CBMC_LIVE_CACHE_MODEL=1 --32 --arch i386
register_case 43 0 "HelixPolicy WeightedYoung --64 (split/reserve/abort-survival)" "cbmc_assist_budget_harness.c" "" --drop-unused-functions -DHELIX_CBMC_WEIGHTED_YOUNG_MODEL=1
register_case 45 0 "HelixPolicy WeightedYoung --32 (32-bit split/reserve/abort-survival)" "cbmc_assist_budget_harness.c" "" --drop-unused-functions -DHELIX_CBMC_WEIGHTED_YOUNG_MODEL=1 --32 --arch i386
# PITFALL: HelixPolicy Core (64/32-bit) is the longest-running single SAT proof
# in the suite; schedule it first (LPT prio 5/6) so it starts at t=0 alongside
# shorter proofs instead of forming a 3-4 minute straggler tail at the end.
register_case 5 1 "HelixPolicy Core (RegionShift/Gaps/Hysteresis/YoungTrigger/Tenuring)" "cbmc_policy_harness.c" "$POLICY_CORE_UNWIND" --drop-unused-functions
register_case 6 1 "HelixPolicy Core --32 (32-bit micro-region/Gaps/Hysteresis/Tenuring)" "cbmc_policy_harness.c" "$POLICY_CORE_UNWIND" --drop-unused-functions --32 --arch i386
register_case 38 0 "HelixPolicy WindowClimber --64 (rollback/PROBE/corrupt/monotonicity)" "cbmc_policy_harness.c" "" --drop-unused-functions -DHELIX_CBMC_CLIMBER_MODEL=1
register_case 40 0 "HelixPolicy WindowClimber --32 (rollback/PROBE/corrupt/monotonicity)" "cbmc_policy_harness.c" "" --drop-unused-functions -DHELIX_CBMC_CLIMBER_MODEL=1 --32 --arch i386
register_case 41 0 "HelixPolicy PinnedTenure & StwRootWork --64 (zero-lag parity/overflow)" "cbmc_policy_harness.c" "main.1:11" --drop-unused-functions -DHELIX_CBMC_STW_ROOT_PIN_MODEL=1
register_case 42 0 "HelixPolicy PinnedTenure & StwRootWork --32 (32-bit zero-lag parity/overflow)" "cbmc_policy_harness.c" "main.1:11" --drop-unused-functions -DHELIX_CBMC_STW_ROOT_PIN_MODEL=1 --32 --arch i386
register_case 43 0 "HelixPolicy PoolFilter & TtspBackoff --64 (zero-FN filter/final-mark/timeout)" "cbmc_policy_harness.c" "" --drop-unused-functions -DHELIX_CBMC_STW_TTSP_FILTER_MODEL=1
register_case 44 0 "HelixPolicy PoolFilter & TtspBackoff --32 (32-bit zero-FN filter/final-mark/timeout)" "cbmc_policy_harness.c" "" --drop-unused-functions -DHELIX_CBMC_STW_TTSP_FILTER_MODEL=1 --32 --arch i386
register_case 44 0 "HelixPolicy MultiRunPreempt --64 (Old-dominated multi-run anti-thrash)" "cbmc_policy_harness.c" "" --drop-unused-functions -DHELIX_CBMC_MULTIRUN_PREEMPT_MODEL=1
register_case 45 0 "HelixPolicy MultiRunPreempt --32 (32-bit Old-dominated multi-run anti-thrash)" "cbmc_policy_harness.c" "" --drop-unused-functions -DHELIX_CBMC_MULTIRUN_PREEMPT_MODEL=1 --32 --arch i386
register_case 46 0 "HelixPolicy CpuScaling --64 (Laws 0-8 continuous millicore & oversub)" "cbmc_policy_harness.c" "" --drop-unused-functions -DHELIX_CBMC_CPU_SCALING_MODEL=1
register_case 47 0 "HelixPolicy CpuScaling --32 (32-bit Laws 0-8 continuous millicore & oversub)" "cbmc_policy_harness.c" "" --drop-unused-functions -DHELIX_CBMC_CPU_SCALING_MODEL=1 --32 --arch i386
register_case 48 0 "HelixPolicy ElasticPacing --64 (Isqrt64/Envelope/MemBalancer/PI/Redline/Scar)" "cbmc_policy_harness.c" "$ELASTIC_UNWIND" --drop-unused-functions -DHELIX_CBMC_ELASTIC_PACING_MODEL=1
register_case 49 0 "HelixPolicy ElasticPacing --32 (32-bit Isqrt64/Envelope/MemBalancer/PI/Redline/Scar)" "cbmc_policy_harness.c" "$ELASTIC_32_UNWIND" --drop-unused-functions -DHELIX_CBMC_ELASTIC_PACING_MODEL=1 --32 --arch i386
register_case 49 0 "HelixPolicy DirectExtMem --64 (ExternalPressure/DirectQuota/Align/Defer)" "cbmc_policy_harness.c" "" --drop-unused-functions -DHELIX_CBMC_DIRECT_EXT_MEM_MODEL=1
register_case 50 0 "HelixPolicy DirectExtMem --32 (32-bit ExternalPressure/DirectQuota/Align/Defer)" "cbmc_policy_harness.c" "" --drop-unused-functions -DHELIX_CBMC_DIRECT_EXT_MEM_MODEL=1 --32 --arch i386
register_case 55 0 "HelixBackingStore & Micro-Regions --64 (No-MMU SRAM arena & budget)" "cbmc_backing_store_32bit_harness.c" "" --drop-unused-functions
register_case 55 0 "HelixBackingStore & Micro-Regions --32 (32-bit No-MMU SRAM arena & budget)" "cbmc_backing_store_32bit_harness.c" "" --drop-unused-functions --32 --arch i386
register_case 60 0 "HelixMemoryControl (Cgroup/SoftMax/Grow/OldHeadroom/MaxYoung/CpuMilli)" "cbmc_memory_control_harness.c" "$MEMCTL_UNWIND" --drop-unused-functions
register_case 61 0 "HelixMemoryControl --32 (32-bit ILP32 >=4GiB clamp/WinJob/SoftMax/CpuMilli)" "cbmc_memory_control_harness.c" "$MEMCTL_UNWIND" --drop-unused-functions --32 --arch i386
register_case 62 0 "HelixMemoryControl LinuxPsi --64 (PSI parser/deadband/mem-cap/THP/EWMA)" "cbmc_memory_control_harness.c" "$PSI_UNWIND" --drop-unused-functions -DHELIX_CBMC_PSI_MODEL=1
register_case 63 0 "HelixMemoryControl LinuxPsi --32 (32-bit PSI parser/deadband/mem-cap/EWMA)" "cbmc_memory_control_harness.c" "$PSI_UNWIND" --drop-unused-functions -DHELIX_CBMC_PSI_MODEL=1 --32 --arch i386
register_case 60 0 "HelixPlatformPolicy & HelixFramePacing (6 platforms/budgets/CpuMilli/VSync)" "cbmc_platform_frame_harness.c" "" --drop-unused-functions
register_case 26 1 "HelixSimd/Bitmap/CompressedRefs/LockWord (Shift=3, 8B)" "cbmc_simd_bitmap_refs_harness.c" "$SIMD_UNWIND" --drop-unused-functions -DSCALANATIVE_HELIX_COMPRESSED_SHIFT=3
register_case 26 1 "HelixSimd/Bitmap/CompressedRefs/LockWord (Shift=4, 16B)" "cbmc_simd_bitmap_refs_harness.c" "$SIMD_UNWIND" --drop-unused-functions -DSCALANATIVE_HELIX_COMPRESSED_SHIFT=4
register_case 29 1 "HelixFreqSketch & SketchHalve64B (256B/64B aging & saturation)" "cbmc_simd_bitmap_refs_harness.c" "$SKETCH_UNWIND" --drop-unused-functions -DHELIX_CBMC_SKETCH_MODEL=1 -DSCALANATIVE_HELIX_COMPRESSED_SHIFT=3
register_case 12 1 "HelixDecayWheel Core + HelixPacer + CyclicSimd --64" "cbmc_decay_wheel_harness.c" "$DECAY_CORE_UNWIND" --drop-unused-functions -DHELIX_CBMC_DECAY_MODE=1
register_case 12 1 "HelixDecayWheel Core + HelixPacer + CyclicSimd --32 (i386)" "cbmc_decay_wheel_harness.c" "$DECAY_CORE_UNWIND" --drop-unused-functions -DHELIX_CBMC_DECAY_MODE=1 --32 --arch i386
register_case 10 1 "HelixDecayWheel Advance Rewind & Lossless Drain --64" "cbmc_decay_wheel_harness.c" "$DECAY_M2_UNWIND" --drop-unused-functions -DHELIX_CBMC_DECAY_MODE=2
register_case 10 1 "HelixDecayWheel Advance Rewind & Lossless Drain --32 (i386)" "cbmc_decay_wheel_harness.c" "$DECAY_M2_UNWIND" --drop-unused-functions -DHELIX_CBMC_DECAY_MODE=2 --32 --arch i386
register_case 10 1 "HelixDecayWheel L1/L2 Cascade & Expiry --64" "cbmc_decay_wheel_harness.c" "$DECAY_M3_UNWIND" --drop-unused-functions -DHELIX_CBMC_DECAY_MODE=3
register_case 10 1 "HelixDecayWheel L1/L2 Cascade & Expiry --32 (i386)" "cbmc_decay_wheel_harness.c" "$DECAY_M3_UNWIND" --drop-unused-functions -DHELIX_CBMC_DECAY_MODE=3 --32 --arch i386
register_case 16 1 "HelixRegion Conservation Core Lifecycle --64" "cbmc_region_conservation_harness.c" "" --drop-unused-functions -DHELIX_CBMC_CONSERVATION_MODE=1
register_case 16 1 "HelixRegion Conservation Core Lifecycle --32 (i386)" "cbmc_region_conservation_harness.c" "" --drop-unused-functions -DHELIX_CBMC_CONSERVATION_MODE=1 --32 --arch i386
register_case 18 1 "HelixRegion Conservation Quarantine + Steal --64" "cbmc_region_conservation_harness.c" "" --drop-unused-functions -DHELIX_CBMC_CONSERVATION_MODE=2
register_case 18 1 "HelixRegion Conservation Quarantine + Steal --32 (i386)" "cbmc_region_conservation_harness.c" "" --drop-unused-functions -DHELIX_CBMC_CONSERVATION_MODE=2 --32 --arch i386
register_case 20 1 "HelixRegion Conservation HotFreeMag + BatchDefer --64" "cbmc_region_conservation_harness.c" "" --drop-unused-functions -DHELIX_CBMC_CONSERVATION_MODE=3
register_case 20 1 "HelixRegion Conservation HotFreeMag + BatchDefer --32 (i386)" "cbmc_region_conservation_harness.c" "" --drop-unused-functions -DHELIX_CBMC_CONSERVATION_MODE=3 --32 --arch i386
register_case 50 0 "HelixStableRef 64-Slot Bitmap & Decode --64" "cbmc_stable_ref_harness.c" "" --drop-unused-functions
register_case 50 0 "HelixStableRef 64-Slot Bitmap & Decode --32 (i386)" "cbmc_stable_ref_harness.c" "" --drop-unused-functions --32 --arch i386
register_case 21 1 "HelixSeparateLockWord 4-Phase Evac Handoff --64 (16B hdr)" "cbmc_separate_lockword_harness.c" "HelixObject_AssertLockWords.0:2" --drop-unused-functions -DHELIX_CBMC_COMPACT_CLASS_REF=1
register_case 21 1 "HelixSeparateLockWord 4-Phase Evac Handoff --32 (8B hdr)" "cbmc_separate_lockword_harness.c" "HelixObject_AssertLockWords.0:2" --drop-unused-functions --32 --arch i386

if [[ "$CASE_IDX" -le 0 ]]; then
  echo "ERROR: zero CBMC cases registered (vacuous configuration)!" >&2
  exit 1
fi
if [[ "$SHARD_TOTAL" -gt "$CASE_IDX" ]]; then
  echo "ERROR: CBMC_SHARD=${SHARD_INDEX}/${SHARD_TOTAL} exceeds total registered cases ($CASE_IDX)." >&2
  exit 2
fi

# PITFALL: Partition cases in snake-order (boustrophedon) AFTER sorting heavy
# proofs first `(1 - heavy, prio, index)`. Plain `pos % N` on paired (--64,
# --32) registrations concentrates all slower 64-bit heavy SAT proofs on odd
# shards; alternating row direction balances both heavy count (+/-1) and
# 64-bit vs 32-bit solver cost evenly across every shard.
CASE_ORDER_RAW=()
for ((i = 0; i < CASE_IDX; i++)); do
  inv_h=$((1 - CASE_HEAVY[$i]))
  CASE_ORDER_RAW+=("$(printf '%d_%03d_%03d' "$inv_h" "${CASE_PRIO[$i]}" "$i")")
done
SORTED_CASE_ORDER=()
while IFS= read -r line; do
  [[ -n "$line" ]] && SORTED_CASE_ORDER+=("$line")
done < <(printf '%s\n' ${CASE_ORDER_RAW[@]+"${CASE_ORDER_RAW[@]}"} | LC_ALL=C sort)

FILTER_LC=""
if [[ -n "$FILTER_SPEC" ]]; then
  FILTER_LC="$(printf '%s' "$FILTER_SPEC" | tr '[:upper:]' '[:lower:]')"
fi

SELECTED_CASE_IDS=()
SHARD_HEAVY_COUNT=0
pos=0
for entry in "${SORTED_CASE_ORDER[@]}"; do
  IFS='_' read -r _ih _p c_oct <<< "$entry"
  c_idx=$((10#$c_oct))
  if [[ -n "$FILTER_LC" ]]; then
    _hay_lc="$(printf '%s %s' "${CASE_NAMES[$c_idx]}" "${CASE_HARNESS[$c_idx]}" | tr '[:upper:]' '[:lower:]')"
    if [[ "$_hay_lc" != *"$FILTER_LC"* ]]; then
      continue
    fi
  fi
  row=$((pos / SHARD_TOTAL))
  col=$((pos % SHARD_TOTAL))
  if [[ $((row % 2)) -eq 0 ]]; then
    target_shard=$((col + 1))
  else
    target_shard=$((SHARD_TOTAL - col))
  fi
  if [[ "$SHARD_ACTIVE" -eq 0 || "$target_shard" -eq "$SHARD_INDEX" ]]; then
    SELECTED_CASE_IDS+=("$c_idx")
    if [[ "${CASE_HEAVY[$c_idx]}" -eq 1 ]]; then
      SHARD_HEAVY_COUNT=$((SHARD_HEAVY_COUNT + 1))
    fi
  fi
  pos=$((pos + 1))
done

SHARD_CASE_COUNT="${#SELECTED_CASE_IDS[@]}"
if [[ "$SHARD_CASE_COUNT" -le 0 ]]; then
  if [[ -n "$FILTER_SPEC" ]]; then
    echo "ERROR: CBMC --filter='${FILTER_SPEC}' (shard=${SHARD_INDEX}/${SHARD_TOTAL}) selected zero cases!" >&2
  else
    echo "ERROR: CBMC_SHARD=${SHARD_INDEX}/${SHARD_TOTAL} selected zero cases!" >&2
  fi
  exit 2
fi

if [[ "$LIST_SHARDS" -eq 1 ]]; then
  echo "=== [CBMC Shard Plan] shard=${SHARD_INDEX}/${SHARD_TOTAL} filter='${FILTER_SPEC:-*}' cases=${SHARD_CASE_COUNT}/${CASE_IDX} heavy=${SHARD_HEAVY_COUNT} ==="
  for c_idx in "${SELECTED_CASE_IDS[@]}"; do
    printf '  case_%02d prio=%02d heavy=%d : %s\n' \
      "$c_idx" "${CASE_PRIO[$c_idx]}" "${CASE_HEAVY[$c_idx]}" "${CASE_NAMES[$c_idx]}"
  done
  exit 0
fi

SHARD_BANNER=""
if [[ "$SHARD_ACTIVE" -eq 1 ]]; then
  SHARD_BANNER=", shard=${SHARD_INDEX}/${SHARD_TOTAL} (${SHARD_CASE_COUNT}/${CASE_IDX} cases, heavy=${SHARD_HEAVY_COUNT})"
fi
echo "=== [Zero-Drift CBMC Gate] $("$CBMC_BIN" --version) (mem=${MEM_GIB}GiB, jobs=$MAX_JOBS, heavy_jobs=$MAX_HEAVY_JOBS, solver=${SOLVER_FLAGS[*]:-default}${SHARD_BANNER}) ==="

SCHED_ENTRIES=()
for c_idx in "${SELECTED_CASE_IDS[@]}"; do
  p="${CASE_PRIO[$c_idx]}"
  SCHED_ENTRIES+=("$(printf '%03d_0_%03d_B' "$p" "$c_idx")")
  SCHED_ENTRIES+=("$(printf '%03d_1_%03d_A' "$p" "$c_idx")")
done

SORTED_SCHED=()
while IFS= read -r line; do
  [[ -n "$line" ]] && SORTED_SCHED+=("$line")
done < <(printf '%s\n' ${SCHED_ENTRIES[@]+"${SCHED_ENTRIES[@]}"} | LC_ALL=C sort)

TOTAL_JOBS="${#SORTED_SCHED[@]}"
if [[ "$TOTAL_JOBS" -ne $((SHARD_CASE_COUNT * 2)) ]]; then
  echo "ERROR: CBMC schedule construction mismatch (got $TOTAL_JOBS, expected $((SHARD_CASE_COUNT * 2)))!" >&2
  exit 1
fi

JOB_LAUNCHED=()
for ((j = 0; j < TOTAL_JOBS; j++)); do
  JOB_LAUNCHED+=(0)
done

CASE_FAIL=()
for ((i = 0; i < CASE_IDX; i++)); do
  CASE_FAIL+=(0)
done

ACTIVE_C_IDX=()
ACTIVE_GATE=()
ACTIVE_IS_HEAVY=()
USED_HEAVY=0
FINISHED_JOBS=0
FAILED=0

while [[ "$FINISHED_JOBS" -lt "$TOTAL_JOBS" ]]; do
  launched_any=0
  if [[ "${#ACTIVE_PIDS[@]}" -lt "$MAX_JOBS" ]]; then
    for ((j = 0; j < TOTAL_JOBS; j++)); do
      [[ "${JOB_LAUNCHED[$j]}" -ne 0 ]] && continue
      [[ "${#ACTIVE_PIDS[@]}" -ge "$MAX_JOBS" ]] && break
      entry="${SORTED_SCHED[$j]}"
      IFS='_' read -r _p _sp c_oct gate <<< "$entry"
      c_idx=$((10#$c_oct))
      is_h="${CASE_HEAVY[$c_idx]}"
      if [[ "$is_h" -eq 1 && "$USED_HEAVY" -ge "$MAX_HEAVY_JOBS" ]]; then
        continue
      fi
      JOB_LAUNCHED[$j]=1
      if [[ "$is_h" -eq 1 ]]; then
        USED_HEAVY=$((USED_HEAVY + 1))
      fi
      log_file="$LOG_DIR/case_${c_idx}_${gate}.log"
      rc_file="$LOG_DIR/rc_${c_idx}_${gate}"
      rm -f "$rc_file" "${rc_file}.tmp"
      (
        set +e
        jrc=1
        inner_pid=""
        publish_cbmc_rc() {
          printf '%s\n' "$jrc" > "${rc_file}.tmp" 2>/dev/null && \
            mv -f "${rc_file}.tmp" "$rc_file" 2>/dev/null || true
        }
        on_cbmc_term() {
          jrc=143
          if [[ -n "$inner_pid" ]]; then
            signal_cbmc_tree TERM "$inner_pid"
            wait "$inner_pid" 2>/dev/null || true
          fi
          exit 143
        }
        trap publish_cbmc_rc EXIT
        trap on_cbmc_term TERM
        ( set -e; run_case_gate "$gate" "$c_idx" ) &
        inner_pid="$!"
        wait "$inner_pid"
        jrc=$?
        exit "$jrc"
      ) >"$log_file" 2>&1 &
      ACTIVE_PIDS+=("$!")
      ACTIVE_C_IDX+=("$c_idx")
      ACTIVE_GATE+=("$gate")
      ACTIVE_IS_HEAVY+=("$is_h")
      launched_any=1
    done
  fi

  next_pids=()
  next_cidx=()
  next_gate=()
  next_heavy=()
  reaped_any=0
  for ((ai = 0; ai < ${#ACTIVE_PIDS[@]}; ai++)); do
    pid="${ACTIVE_PIDS[$ai]}"
    c_idx="${ACTIVE_C_IDX[$ai]}"
    gate="${ACTIVE_GATE[$ai]}"
    is_h="${ACTIVE_IS_HEAVY[$ai]}"
    rc_file="$LOG_DIR/rc_${c_idx}_${gate}"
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
      FINISHED_JOBS=$((FINISHED_JOBS + 1))
      if [[ "$is_h" -eq 1 ]]; then
        USED_HEAVY=$((USED_HEAVY - 1))
      fi
      if [[ "$jrc" != "0" ]]; then
        CASE_FAIL[$c_idx]=1
        FAILED=1
      fi
      reaped_any=1
    else
      next_pids+=("$pid")
      next_cidx+=("$c_idx")
      next_gate+=("$gate")
      next_heavy+=("$is_h")
    fi
  done
  ACTIVE_PIDS=(${next_pids[@]+"${next_pids[@]}"})
  ACTIVE_C_IDX=(${next_cidx[@]+"${next_cidx[@]}"})
  ACTIVE_GATE=(${next_gate[@]+"${next_gate[@]}"})
  ACTIVE_IS_HEAVY=(${next_heavy[@]+"${next_heavy[@]}"})

  if [[ "$reaped_any" -eq 0 && "$launched_any" -eq 0 && "$FINISHED_JOBS" -lt "$TOTAL_JOBS" ]]; then
    sleep 0.08 2>/dev/null || sleep 1
  fi
done

for i in "${SELECTED_CASE_IDS[@]}"; do
  echo "--- CBMC Case: ${CASE_NAMES[$i]} ---"
  log_a="$LOG_DIR/case_${i}_A.log"
  log_b="$LOG_DIR/case_${i}_B.log"
  [[ -f "$log_a" ]] && cat "$log_a"
  [[ -f "$log_b" ]] && cat "$log_b"
  if [[ ! -f "$log_a" ]] || ! grep -Fq "[Gate A Self-Test PASS]" "$log_a"; then
    CASE_FAIL[$i]=1
    FAILED=1
  fi
  if [[ ! -f "$log_b" ]] || ! grep -Fq "[Gate B PASS]" "$log_b"; then
    CASE_FAIL[$i]=1
    FAILED=1
  fi
  if [[ "${CASE_FAIL[$i]}" -ne 0 ]]; then
    echo "FAIL [CBMC]: Case '${CASE_NAMES[$i]}' failed verification" >&2
  fi
done

if [[ "$FAILED" -ne 0 ]]; then
  exit 1
fi
if [[ "$SHARD_ACTIVE" -eq 1 ]]; then
  echo "ALL ${SHARD_CASE_COUNT}/${CASE_IDX} HELIX GC CBMC REAL-C PROOFS PASSED (shard ${SHARD_INDEX}/${SHARD_TOTAL})."
else
  echo "ALL $CASE_IDX HELIX GC CBMC REAL-C PROOFS PASSED."
fi

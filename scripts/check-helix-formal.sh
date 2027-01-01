#!/usr/bin/env bash
set -euo pipefail

unset RUN_DIR

MODE="full"
CLI_MODE_SET=""
APALACHE_LENGTH_ENV_SET=0
WORKSPAN_LENGTH_ENV_SET=0
if [[ "${APALACHE_LENGTH+x}" == "x" ]]; then
  APALACHE_LENGTH_ENV_SET=1
else
  APALACHE_LENGTH="16"
fi
if [[ "${WORKSPAN_LENGTH+x}" == "x" ]]; then
  WORKSPAN_LENGTH_ENV_SET=1
else
  WORKSPAN_LENGTH="16"
fi
CLI_JOBS=""
CLI_JOBS_SET=0
CLI_SERIAL_SET=0
LEAN_FILTER=""
TLA_FILTER=""

while [[ $# -gt 0 ]]; do
  case "$1" in
    --quick)
      if [[ -n "$CLI_MODE_SET" && "$CLI_MODE_SET" != "quick" ]]; then
        echo "ERROR: --quick cannot be combined with --${CLI_MODE_SET}." >&2
        exit 2
      fi
      CLI_MODE_SET="quick"
      MODE="quick"
      if [[ "$APALACHE_LENGTH_ENV_SET" -eq 0 ]]; then
        APALACHE_LENGTH="${APALACHE_LENGTH_QUICK:-10}"
      fi
      if [[ "$WORKSPAN_LENGTH_ENV_SET" -eq 0 ]]; then
        WORKSPAN_LENGTH="${WORKSPAN_LENGTH_QUICK:-10}"
      fi
      shift
      ;;
    --lean-only)
      if [[ -n "$CLI_MODE_SET" && "$CLI_MODE_SET" != "lean-only" ]]; then
        echo "ERROR: --lean-only cannot be combined with --${CLI_MODE_SET}." >&2
        exit 2
      fi
      CLI_MODE_SET="lean-only"
      MODE="lean-only"
      shift
      ;;
    --lean-filter)
      if [[ $# -lt 2 || "$2" == -* ]]; then
        echo "ERROR: --lean-filter requires a non-empty module substring (e.g. Elastic, Delta, Pin)." >&2
        exit 2
      fi
      if [[ -n "$CLI_MODE_SET" && "$CLI_MODE_SET" != "lean-only" ]]; then
        echo "ERROR: --lean-filter cannot be combined with --${CLI_MODE_SET}." >&2
        exit 2
      fi
      CLI_MODE_SET="lean-only"
      MODE="lean-only"
      LEAN_FILTER="$2"
      shift 2
      ;;
    --lean-filter=*)
      if [[ -n "$CLI_MODE_SET" && "$CLI_MODE_SET" != "lean-only" ]]; then
        echo "ERROR: --lean-filter cannot be combined with --${CLI_MODE_SET}." >&2
        exit 2
      fi
      CLI_MODE_SET="lean-only"
      MODE="lean-only"
      LEAN_FILTER="${1#--lean-filter=}"
      if [[ -z "$LEAN_FILTER" ]]; then
        echo "ERROR: --lean-filter requires a non-empty module substring." >&2
        exit 2
      fi
      shift
      ;;
    --tla-only)
      if [[ $# -lt 2 || "$2" == -* ]]; then
        echo "ERROR: --tla-only requires a spec substring (e.g. elastic, delta, safety, all)." >&2
        exit 2
      fi
      if [[ -n "$CLI_MODE_SET" && "$CLI_MODE_SET" != "tla-only" ]]; then
        echo "ERROR: --tla-only cannot be combined with --${CLI_MODE_SET}." >&2
        exit 2
      fi
      CLI_MODE_SET="tla-only"
      MODE="tla-only"
      TLA_FILTER="$2"
      shift 2
      ;;
    --tla-only=*)
      if [[ -n "$CLI_MODE_SET" && "$CLI_MODE_SET" != "tla-only" ]]; then
        echo "ERROR: --tla-only cannot be combined with --${CLI_MODE_SET}." >&2
        exit 2
      fi
      CLI_MODE_SET="tla-only"
      MODE="tla-only"
      TLA_FILTER="${1#--tla-only=}"
      if [[ -z "$TLA_FILTER" ]]; then
        echo "ERROR: --tla-only requires a non-empty spec substring." >&2
        exit 2
      fi
      shift
      ;;
    --serial)
      if [[ "$CLI_JOBS_SET" -eq 1 ]]; then
        echo "ERROR: --serial cannot be combined with --jobs." >&2
        exit 2
      fi
      CLI_SERIAL_SET=1
      shift
      ;;
    --jobs)
      if [[ "$CLI_SERIAL_SET" -eq 1 ]]; then
        echo "ERROR: --jobs cannot be combined with --serial." >&2
        exit 2
      fi
      if [[ "$CLI_JOBS_SET" -eq 1 ]]; then
        echo "ERROR: duplicate --jobs argument." >&2
        exit 2
      fi
      if [[ $# -lt 2 || "$2" == -* ]]; then
        echo "ERROR: --jobs requires a positive integer argument." >&2
        exit 2
      fi
      CLI_JOBS_SET=1
      CLI_JOBS="$2"
      shift 2
      ;;
    --jobs=*)
      if [[ "$CLI_SERIAL_SET" -eq 1 ]]; then
        echo "ERROR: --jobs cannot be combined with --serial." >&2
        exit 2
      fi
      if [[ "$CLI_JOBS_SET" -eq 1 ]]; then
        echo "ERROR: duplicate --jobs argument." >&2
        exit 2
      fi
      CLI_JOBS_SET=1
      CLI_JOBS="${1#--jobs=}"
      shift
      ;;
    -h|--help)
      cat <<'USAGE'
Usage: scripts/check-helix-formal.sh [--quick | --lean-only [--lean-filter SUBSTR] | --tla-only SUBSTR] [--jobs N | --serial]

Targeted fast-iteration options:
  --lean-filter SUBSTR    Run only Lean 4 modules matching SUBSTR (case-insensitive,
                          e.g. Elastic, Delta, Pin, Barriers, WorkSpan, Safety, SRQ, GTFast).
  --tla-only SUBSTR       Run only Apalache TLA+ specs matching SUBSTR (case-insensitive,
                          e.g. elastic, delta, safety, workspan, pin, seplw, srq, gtfast, loopver, all).

Verifies Helix GC's 7-layer formal safety, quantitative & zero-drift verification gates:
  1. Lean 4.19.0 unbounded inductive safety & compiler barrier proofs (HelixConcurrentGC.lean, HelixPinRescue.lean, HelixDeltaDemotion.lean, HelixBarrierSoundness.lean, zero sorry)
  2. Lean 4.19.0 unbounded Brent Work-Span & Two-Gear proof (HelixWorkSpan.lean, zero sorry)
  3. Z3 SMT adversarial topology counterexample search & 6-topology simulator (check-helix-workspan.py)
  4. Layer 5 multi-cycle Pacing & Grouping DES + Hypothesis phase-transition fuzzer (check-helix-pacing.py)
  4b. Layer 4 Microarchitectural Roofline / Cache-Line ABI & Hot-Path SIMD/MCA gates (check-helix-roofline.py, check-helix-mca.sh)
  4c. Layer 6 GenMC RC11/ARMv8 DPOR weak-memory verification on 28 lock-free C11 microkernels (check-helix-genmc.sh)
  4d. Layer 7 Zero-Drift Direct-C & Mixed-Size Gates (check-helix-thread-safety.sh, check-helix-cbmc.sh, check-helix-herd7.sh, check-helix-libfuzzer.sh)
  5. Apalache 0.63.0 Snowcat typecheck + symbolic model check + randomized deep simulation:
     - HelixConcurrentGC.tla (qualitative concurrency safety)
     - HelixWorkSpan.tla (quantitative Min-Time-Advance virtual-clock makespan skew)
     - HelixPinRescue.tla (pin-aware Full STW sweep, recycled gaps & anti-thrashing)
     - HelixDeltaDemotion.tla (Phase 4 double-buffered delta-to-RSet demotion & 3-state cards)

Environment overrides:
  LEAN_BIN                Path to Lean 4 binary
  APALACHE_BIN            Path to apalache-mc binary
  APALACHE_LENGTH         Bounded model-check trace length for safety spec (default: 16, --quick: 10)
  WORKSPAN_LENGTH         Bounded model-check trace length for Work-Span spec (default: 16, --quick: 10)
  FORMAL_JOBS             Max parallel CPU weight budget across formal DAG (1..256; default: P/E-core & RAM-bounded budget)
  FORMAL_SERIAL           Set to 1 to force sequential stage execution (same as --serial / FORMAL_JOBS=1)
  APALACHE_JOBS           Max concurrent Apalache JVM processes when FORMAL_JOBS > 1 (1..256, clamped to RAM & FORMAL_JOBS)
  HELIX_APALACHE_JVM_ARGS JVM flags for Apalache (default: '-Xmx2048m -XX:ActiveProcessorCount=2')
  REQUIRE_ALL_FORMAL      Set to 1 to fail-closed if ANY optional Layer-6/7 verifier
                          (GenMC, Clang TSA, CBMC, herd7, libFuzzer) is missing
USAGE
      exit 0
      ;;
    *)
      echo "Unknown option: $1" >&2
      exit 2
      ;;
  esac
done

validate_jobs_int() {
  local label="$1"
  local raw="$2"
  case "$raw" in
    ''|*[!0-9]*|??????????*)
      echo "ERROR: ${label} must be an integer in 1..256, got '${raw}'." >&2
      exit 2
      ;;
  esac
  local parsed=$((10#$raw))
  if [[ "$parsed" -lt 1 || "$parsed" -gt 256 ]]; then
    echo "ERROR: ${label} must be in 1..256, got '${raw}'." >&2
    exit 2
  fi
  echo "$parsed"
}

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
source "$ROOT/scripts/helix-host-resources.sh"
FORMAL_DIR="$ROOT/nativelib/src/test/formal/helix"
TLA_SPEC="$FORMAL_DIR/HelixConcurrentGC.tla"
TLA_CFG="$FORMAL_DIR/HelixConcurrentGC.cfg"
LEAN_SPEC="$FORMAL_DIR/HelixConcurrentGC.lean"
WS_TLA_SPEC="$FORMAL_DIR/HelixWorkSpan.tla"
WS_TLA_CFG="$FORMAL_DIR/HelixWorkSpan.cfg"
WS_LEAN_SPEC="$FORMAL_DIR/HelixWorkSpan.lean"
PIN_TLA_SPEC="$FORMAL_DIR/HelixPinRescue.tla"
PIN_TLA_CFG="$FORMAL_DIR/HelixPinRescue.cfg"
PIN_LEAN_SPEC="$FORMAL_DIR/HelixPinRescue.lean"
DELTA_TLA_SPEC="$FORMAL_DIR/HelixDeltaDemotion.tla"
DELTA_TLA_CFG="$FORMAL_DIR/HelixDeltaDemotion.cfg"
DELTA_LEAN_SPEC="$FORMAL_DIR/HelixDeltaDemotion.lean"
SEPLW_TLA_SPEC="$FORMAL_DIR/HelixSeparateLockWord.tla"
SEPLW_TLA_CFG="$FORMAL_DIR/HelixSeparateLockWord.cfg"
BARRIER_LEAN_SPEC="$FORMAL_DIR/HelixBarrierSoundness.lean"
SRQ_LEAN_SPEC="$FORMAL_DIR/HelixSuperRegionQuads.lean"
SRQ_TLA_SPEC="$FORMAL_DIR/HelixSuperRegionQuads.tla"
SRQ_TLA_CFG="$FORMAL_DIR/HelixSuperRegionQuads.cfg"
GTFAST_LEAN_SPEC="$FORMAL_DIR/HelixGreenTeaFastPath.lean"
GTFAST_TLA_SPEC="$FORMAL_DIR/HelixGreenTeaFastPath.tla"
GTFAST_TLA_CFG="$FORMAL_DIR/HelixGreenTeaFastPath.cfg"
ELASTIC_LEAN_SPEC="$FORMAL_DIR/HelixElasticPacing.lean"
LAZYVALS_LEAN_SPEC="$FORMAL_DIR/HelixLazyVals.lean"
ELASTIC_TLA_SPEC="$FORMAL_DIR/HelixElasticPacing.tla"
ELASTIC_TLA_CFG="$FORMAL_DIR/HelixElasticPacing.cfg"
LOOPVER_TLA_SPEC="$FORMAL_DIR/HelixLoopVersioning.tla"
LOOPVER_TLA_CFG="$FORMAL_DIR/HelixLoopVersioning.cfg"
DIRECT_TLA_SPEC="$FORMAL_DIR/HelixDirectMemory.tla"
DIRECT_TLA_CFG="$FORMAL_DIR/HelixDirectMemory.cfg"
WS_PY_GATE="$ROOT/scripts/check-helix-workspan.py"
PACING_PY_GATE="$ROOT/scripts/check-helix-pacing.py"
ROOFLINE_PY_GATE="$ROOT/scripts/check-helix-roofline.py"
MCA_SH_GATE="$ROOT/scripts/check-helix-mca.sh"
GENMC_SH_GATE="$ROOT/scripts/check-helix-genmc.sh"
TSA_SH_GATE="$ROOT/scripts/check-helix-thread-safety.sh"
CBMC_SH_GATE="$ROOT/scripts/check-helix-cbmc.sh"
HERD7_SH_GATE="$ROOT/scripts/check-helix-herd7.sh"
LIBFUZZER_SH_GATE="$ROOT/scripts/check-helix-libfuzzer.sh"

NCPU="$(helix_detect_effective_cpus)"
PCORES="$(helix_detect_perf_cores "$NCPU")"
MEM_GIB="$(helix_detect_effective_mem_gib)"

FORMAL_SERIAL="${FORMAL_SERIAL:-0}"
case "$FORMAL_SERIAL" in
  0|1) ;;
  *) echo "ERROR: FORMAL_SERIAL must be 0 or 1, got '$FORMAL_SERIAL'." >&2; exit 2 ;;
esac
if [[ "$CLI_JOBS_SET" -eq 1 && "$FORMAL_SERIAL" == "1" ]]; then
  echo "ERROR: FORMAL_SERIAL=1 cannot be combined with --jobs." >&2
  exit 2
fi

if [[ "$CLI_JOBS_SET" -eq 1 ]]; then
  MAX_FORMAL_JOBS="$(validate_jobs_int "--jobs" "$CLI_JOBS")"
elif [[ "$CLI_SERIAL_SET" -eq 1 || "$FORMAL_SERIAL" == "1" ]]; then
  MAX_FORMAL_JOBS=1
elif [[ "${FORMAL_JOBS+x}" == "x" ]]; then
  MAX_FORMAL_JOBS="$(validate_jobs_int "FORMAL_JOBS" "$FORMAL_JOBS")"
else
  # Default budget balances heterogeneous P/E cores and physical/cgroup RAM so
  # small-RAM CI runners (<=4 GiB -> 1, 5-8 GiB -> <=2, 9-12 GiB -> <=3) and
  # 16 GiB laptops (-> <=6) never trigger swap thrashing under CBMC + Apalache.
  if [[ "$MEM_GIB" -le 4 || "$NCPU" -le 1 ]]; then
    DEFAULT_BUDGET=1
  else
    DEFAULT_BUDGET=$(( (NCPU + PCORES + 2) / 2 ))
    if [[ "$MEM_GIB" -le 8 ]]; then
      MEM_BUDGET=2
    elif [[ "$MEM_GIB" -le 12 ]]; then
      MEM_BUDGET=3
    elif [[ "$MEM_GIB" -le 16 ]]; then
      MEM_BUDGET=6
    else
      MEM_BUDGET=$(( MEM_GIB / 2 ))
    fi
    [[ "$MEM_BUDGET" -lt 1 ]] && MEM_BUDGET=1
    [[ "$DEFAULT_BUDGET" -gt "$MEM_BUDGET" ]] && DEFAULT_BUDGET="$MEM_BUDGET"
    [[ "$DEFAULT_BUDGET" -gt "$NCPU" ]] && DEFAULT_BUDGET="$NCPU"
    [[ "$DEFAULT_BUDGET" -lt 1 ]] && DEFAULT_BUDGET=1
  fi
  MAX_FORMAL_JOBS="$DEFAULT_BUDGET"
fi

for _len_name in APALACHE_LENGTH WORKSPAN_LENGTH; do
  _len_val="${!_len_name}"
  case "$_len_val" in
    ''|*[!0-9]*|??????????*)
      echo "ERROR: ${_len_name} must be an integer in 4..4096, got '$_len_val'." >&2
      exit 2
      ;;
  esac
  _len_parsed=$((10#$_len_val))
  if [[ "$_len_parsed" -lt 4 || "$_len_parsed" -gt 4096 ]]; then
    echo "ERROR: ${_len_name} must be in 4..4096 (non-vacuous depth floor >= 4), got '$_len_val'." >&2
    exit 2
  fi
  printf -v "$_len_name" '%d' "$_len_parsed"
done

# Fail-closed formal mode: setting REQUIRE_ALL_FORMAL=1 prevents silent skips
# across ALL Layer-6/7 external verifiers (GenMC, Clang TSA, CBMC, herd7,
# libFuzzer) and auto-adds opam's bin directory for herd7 when installed.
REQUIRE_ALL_FORMAL="${REQUIRE_ALL_FORMAL:-0}"
case "$REQUIRE_ALL_FORMAL" in
  0|1) ;;
  *) echo "ERROR: REQUIRE_ALL_FORMAL must be 0 or 1, got '$REQUIRE_ALL_FORMAL'." >&2; exit 2 ;;
esac
REQUIRE_TSA="${REQUIRE_TSA:-0}"
case "$REQUIRE_TSA" in
  0|1) ;;
  *) echo "ERROR: REQUIRE_TSA must be 0 or 1, got '$REQUIRE_TSA'." >&2; exit 2 ;;
esac
if [[ -d "$HOME/.opam/default/bin" ]]; then
  export PATH="$PATH:$HOME/.opam/default/bin"
fi
if [[ "$REQUIRE_ALL_FORMAL" == "1" ]]; then
  export REQUIRE_GENMC=1
  export REQUIRE_TSA=1
  export REQUIRE_CBMC=1
  export REQUIRE_HERD7=1
  export REQUIRE_LIBFUZZER=1
fi

# Validate any explicit sub-runner job overrides upfront before launching work.
if [[ "${APALACHE_JOBS+x}" == "x" ]]; then
  PARSED_AP_JOBS="$(validate_jobs_int "APALACHE_JOBS" "$APALACHE_JOBS")"
fi
if [[ "${CBMC_JOBS+x}" == "x" ]]; then
  PARSED_CBMC_JOBS="$(validate_jobs_int "CBMC_JOBS" "$CBMC_JOBS")"
fi
if [[ "${CBMC_HEAVY_JOBS+x}" == "x" ]]; then
  PARSED_CBMC_HEAVY="$(validate_jobs_int "CBMC_HEAVY_JOBS" "$CBMC_HEAVY_JOBS")"
fi
if [[ "${GENMC_JOBS+x}" == "x" ]]; then
  PARSED_GENMC_JOBS="$(validate_jobs_int "GENMC_JOBS" "$GENMC_JOBS")"
fi
if [[ "${PACING_JOBS+x}" == "x" ]]; then
  PARSED_PACING_JOBS="$(validate_jobs_int "PACING_JOBS" "$PACING_JOBS")"
fi
if [[ "${HERD7_JOBS+x}" == "x" ]]; then
  PARSED_HERD7_JOBS="$(validate_jobs_int "HERD7_JOBS" "$HERD7_JOBS")"
fi
if [[ "${HELIX_TSA_JOBS+x}" == "x" ]]; then
  PARSED_TSA_JOBS="$(validate_jobs_int "HELIX_TSA_JOBS" "$HELIX_TSA_JOBS")"
fi

# --- Locate Lean 4.19.0 ---
if [[ "${LEAN_BIN+x}" == "x" ]]; then
  if [[ -z "$LEAN_BIN" || ! -f "$LEAN_BIN" || ! -x "$LEAN_BIN" ]]; then
    echo "ERROR: LEAN_BIN is not an executable file: '${LEAN_BIN}'." >&2
    exit 2
  fi
else
  for candidate in \
    "$ROOT"/target/Debug/formal-tools/lean-extract/lean-4.19.0-*/bin/lean \
    "$(command -v lean 2>/dev/null || true)"; do
    if [[ -n "$candidate" && -f "$candidate" && -x "$candidate" ]]; then
      LEAN_BIN="$candidate"
      break
    fi
  done
fi

if [[ -z "${LEAN_BIN:-}" || ! -f "$LEAN_BIN" || ! -x "$LEAN_BIN" ]]; then
  echo "ERROR: Lean 4 binary not found. Set LEAN_BIN or install Lean 4.19.0 under target/Debug/formal-tools/." >&2
  exit 1
fi
LEAN_VER_OUT="$("$LEAN_BIN" --version 2>&1 || true)"
if ! grep -qE 'Lean \(version 4\.' <<<"$LEAN_VER_OUT"; then
  echo "ERROR: Expected Lean 4 binary at '$LEAN_BIN', got: $LEAN_VER_OUT" >&2
  exit 1
fi

FORMAL_RUN_DIR=""
ACTIVE_PIDS=()
TREE_PIDS=()
CLEANUP_TREE_PIDS=()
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
    *) return 1 ;;
  esac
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

collect_stopped_tree_postorder() {
  local p="$1"
  if kill -STOP "$p" 2>/dev/null; then
    wait_pid_stopped_bounded "$p"
  fi
  local children child
  children="$(pgrep -P "$p" 2>/dev/null || true)"
  for child in $children; do
    collect_stopped_tree_postorder "$child"
  done
  TREE_PIDS+=("$p")
}

signal_tree() {
  local sig="$1"
  local root="$2"
  TREE_PIDS=()
  collect_stopped_tree_postorder "$root"
  local tp
  for tp in ${TREE_PIDS[@]+"${TREE_PIDS[@]}"}; do
    CLEANUP_TREE_PIDS+=("$tp")
    kill "-$sig" "$tp" 2>/dev/null || true
    if [[ "$sig" != "KILL" && "$sig" != "STOP" ]]; then
      kill -CONT "$tp" 2>/dev/null || true
    fi
  done
}

terminate_active_pids() {
  if [[ "${#ACTIVE_PIDS[@]}" -gt 0 ]]; then
    CLEANUP_TREE_PIDS=()
    local p
    for p in "${ACTIVE_PIDS[@]}"; do
      signal_tree TERM "$p"
    done
    local attempt alive
    for attempt in 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20; do
      alive=0
      for p in ${CLEANUP_TREE_PIDS[@]+"${CLEANUP_TREE_PIDS[@]}"}; do
        if ! is_pid_dead_or_zombie "$p"; then
          alive=1
          break
        fi
      done
      [[ "$alive" -eq 0 ]] && break
      sleep 0.15 2>/dev/null || sleep 1
    done
    for p in ${CLEANUP_TREE_PIDS[@]+"${CLEANUP_TREE_PIDS[@]}"}; do
      if ! is_pid_dead_or_zombie "$p"; then
        signal_tree KILL "$p"
      fi
    done
    wait "${ACTIVE_PIDS[@]}" 2>/dev/null || true
    ACTIVE_PIDS=()
    CLEANUP_TREE_PIDS=()
  fi
}

cleanup_formal() {
  [[ "$CLEANUP_DONE" -eq 1 ]] && return 0
  CLEANUP_DONE=1
  trap '' INT TERM
  trap - EXIT
  terminate_active_pids
  if [[ -n "$FORMAL_RUN_DIR" ]]; then
    rm -rf "$FORMAL_RUN_DIR"
    FORMAL_RUN_DIR=""
  fi
}
trap cleanup_formal EXIT
trap 'exit 130' INT
trap 'exit 143' TERM

OUT_BASE="$ROOT/target/Debug/formal-runs"
mkdir -p "$OUT_BASE"
FORMAL_RUN_DIR="$(mktemp -d "$OUT_BASE/formal_dag.XXXXXX")"
export TMPDIR="$FORMAL_RUN_DIR/tmp_main"
mkdir -p "$TMPDIR"

# Single-pass Lean 4 kernel proof + non-vacuous #print axioms audit:
# Compiles the entire spec and prints all theorem axioms in a single Lean pass,
# asserting exit status 0, asserting EVERY listed theorem produced an exact
# fixed-string axiom report line (preventing silent stdin truncation), and
# rejecting sorryAx or non-constructive/unsound axioms.
verify_lean_spec() {
  local header="$1"
  local print_ver="$2"
  local spec_path="$3"
  local pass_msg="$4"
  shift 4
  local thms=("$@")

  # Auto-discover all public top-level `theorem <Name>` declarations inside
  # `spec_path` (tracking `namespace <NS>` / `end <NS>`) so newly added Lean 4
  # theorems are always covered by `#print axioms` even if not manually listed.
  local auto_thm existing dup
  while IFS= read -r auto_thm; do
    [[ -z "$auto_thm" ]] && continue
    dup=0
    for existing in ${thms[@]+"${thms[@]}"}; do
      if [[ "$existing" == "$auto_thm" ]]; then
        dup=1
        break
      fi
    done
    if [[ "$dup" -eq 0 ]]; then
      thms+=("$auto_thm")
    fi
  done < <(awk '
    /^[[:space:]]*namespace[[:space:]]+[A-Za-z0-9_.]+/ {
      line = $0
      sub(/^[[:space:]]*namespace[[:space:]]+/, "", line)
      sub(/[[:space:]].*$/, "", line)
      ns_depth++
      ns_stack[ns_depth] = line
      next
    }
    /^[[:space:]]*end[[:space:]]+[A-Za-z0-9_.]+/ {
      line = $0
      sub(/^[[:space:]]*end[[:space:]]+/, "", line)
      sub(/[[:space:]].*$/, "", line)
      if (ns_depth > 0 && ns_stack[ns_depth] == line) {
        delete ns_stack[ns_depth]
        ns_depth--
      }
      next
    }
    /^theorem[[:space:]]+[A-Za-z0-9_\047]+/ {
      line = $0
      sub(/^theorem[[:space:]]+/, "", line)
      match(line, /^[A-Za-z0-9_\047]+/)
      tname = substr(line, RSTART, RLENGTH)
      prefix = ""
      for (i = 1; i <= ns_depth; i++) {
        prefix = prefix ns_stack[i] "."
      }
      print prefix tname
    }
  ' "$spec_path")

  if [[ "${#thms[@]}" -eq 0 ]]; then
    echo "ERROR: zero theorems discovered for '#print axioms' in $(basename "$spec_path")!" >&2
    return 1
  fi

  echo "$header"
  if [[ "$print_ver" == "1" ]]; then
    "$LEAN_BIN" --version
  fi

  local print_cmds=""
  local thm
  for thm in "${thms[@]}"; do
    print_cmds+="#print axioms ${thm}"$'\n'
  done

  set +e
  local axiom_out
  axiom_out="$(
    { cat "$spec_path"; printf '\n%s' "$print_cmds"; } | "$LEAN_BIN" --stdin 2>&1
  )"
  local rc=$?
  set -e

  echo "$axiom_out"
  if [[ "$rc" -ne 0 ]]; then
    echo "ERROR: Lean 4 verification failed for $(basename "$spec_path") (rc=$rc)!" >&2
    return 1
  fi
  if grep -qE "declaration uses 'sorry'|sorryAx" <<<"$axiom_out"; then
    echo "ERROR: 'sorry' or sorryAx detected in $(basename "$spec_path")!" >&2
    return 1
  fi
  for thm in "${thms[@]}"; do
    if ! awk -v t="'${thm}'" '
      BEGIN { found = 0; bad = 0 }
      $0 == t " does not depend on any axioms" { found = 1; next }
      index($0, t " depends on axioms: ") == 1 {
        rest = substr($0, length(t " depends on axioms: ") + 1)
        while (rest ~ /^\[/ && rest !~ /\]$/ && (getline cont > 0)) {
          sub(/^[[:space:]]+/, " ", cont)
          rest = rest cont
        }
        if (rest !~ /^\[[^]]+\]$/) { bad = 1; next }
        inner = substr(rest, 2, length(rest) - 2)
        n = split(inner, arr, /,[[:space:]]*/)
        if (n < 1) { bad = 1; next }
        for (i = 1; i <= n; i++) {
          gsub(/^[[:space:]]+|[[:space:]]+$/, "", arr[i])
          if (arr[i] != "propext" && arr[i] != "Quot.sound") {
            bad = 1
          }
        }
        found = 1
      }
      END { exit (found && !bad) ? 0 : 1 }
    ' <<<"$axiom_out"; then
      echo "ERROR: Missing or disallowed '#print axioms ${thm}' report in $(basename "$spec_path") (allowlist: propext, Quot.sound)!" >&2
      return 1
    fi
  done
  echo "$pass_msg"
}

run_lean_1_safety() {
  verify_lean_spec \
    "=== [1/5] Lean 4 Unbounded Safety Proof (HelixConcurrentGC.lean) ===" \
    "1" \
    "$LEAN_SPEC" \
    "Lean 4 safety proof PASSED (zero sorry, constructive Core/Std axioms only)." \
    "HelixConcurrentGC.evacActive_bitmask_abi" \
    "HelixConcurrentGC.evacActive_clear_young_preserves_old" \
    "HelixConcurrentGC.evacActive_clear_old_preserves_young" \
    "HelixConcurrentGC.cyclePin_clear_young_preserves_old" \
    "HelixConcurrentGC.cyclePin_clear_old_preserves_young" \
    "HelixConcurrentGC.reachable_safe" \
    "HelixConcurrentGC.preemptive_ygc_mid_phase4_reachable"
}

run_lean_2_workspan() {
  verify_lean_spec \
    "=== [2/5] Lean 4 Unbounded Work-Span Brent Proof (HelixWorkSpan.lean) ===" \
    "0" \
    "$WS_LEAN_SPEC" \
    "Lean 4 Work-Span Brent proof PASSED (zero sorry, constructive Core/Std axioms only)." \
    "HelixWorkSpan.brent_makespan_bound" \
    "HelixWorkSpan.over_decomposition_efficiency" \
    "HelixWorkSpan.twoGear_span_bounded" \
    "HelixWorkSpan.twoGear_zero_empty_dram_reads" \
    "HelixWorkSpan.twoGear_fast_skip_reaches_region_end" \
    "HelixWorkSpan.twoGear_strict_progress" \
    "HelixWorkSpan.helix_twoGear_brent_guarantee" \
    "HelixWorkSpan.old_single_gear_12gb_skew_counterexample" \
    "HelixWorkSpan.helix_twoGear_12gb_over_decomposed"
}

run_lean_2b_pin() {
  verify_lean_spec \
    "=== [2b/5] Lean 4 Unbounded Pin-Rescue & Recycled-Gap Proof (HelixPinRescue.lean) ===" \
    "0" \
    "$PIN_LEAN_SPEC" \
    "Lean 4 Pin-Rescue proof PASSED (zero sorry, constructive Core/Std axioms only)." \
    "HelixPinRescue.lockWord_storeState_preserves_hash" \
    "HelixPinRescue.lockWord_storeState_sets_state" \
    "HelixPinRescue.lockWord_installHash_preserves_state" \
    "HelixPinRescue.lockWord_installHash_sets_hash" \
    "HelixPinRescue.aligned_gap_strictly_disjoint" \
    "HelixPinRescue.tail_gap_strictly_disjoint" \
    "HelixPinRescue.tams_guard_protects_compact_targets" \
    "HelixPinRescue.moved_holder_discovered_via_allocBitmap" \
    "HelixPinRescue.intraCard_granuleStep_finds_survivor" \
    "HelixPinRescue.pin_rescue_reachable_safe" \
    "HelixPinRescue.gap_progress_conservation" \
    "HelixPinRescue.amortized_gaps_consumed_before_proactive_gc" \
    "HelixPinRescue.pin_rescue_full_cycle_witness" \
    "HelixPinRescue.separate_lockword_sentinels_disjoint_from_valid" \
    "HelixPinRescue.separate_lockword_evac_reachable_coherent" \
    "HelixPinRescue.separate_lockword_full_5state_witness" \
    "HelixPinRescue.broken_prefwd_copy_split_brain_counterexample" \
    "HelixPinRescue.broken_unconditional_storeState_clobbers_seal_counterexample" \
    "HelixPinRescue.starved_nursery_cap_and_active_stalls_bounds" \
    "HelixPinRescue.starved_nursery_old_preference_scale_invariant" \
    "HelixPinRescue.no_full_stw_before_fresh_old_gc" \
    "HelixPinRescue.escalation_step_strictly_decreases_measure" \
    "HelixPinRescue.escalation_reaches_full_within_measure" \
    "HelixPinRescue.oom_escalation_bounded_zero_livelock" \
    "HelixPinRescue.legacy_small_stalls_bypass_counterexample" \
    "HelixPinRescue.cold_start_respects_nursery_and_calibration_cap" \
    "HelixPinRescue.plab_slack_bounds_and_dual_pool_headroom" \
    "HelixPinRescue.cold_start_near_cap_zero_evac_abort" \
    "HelixPinRescue.legacy_12g_cold_start_and_tiny_slack_counterexample" \
    "HelixPinRescue.rescued_region_weak_referent_never_stamps_leaf_hit_or_pin" \
    "HelixPinRescue.broken_rescue_all_refs_mode_resurrects_dead_young_eager_counterexample" \
    "HelixPinRescue.post_conc_weak_window_b_drain_clears_residual_weak_ref" \
    "HelixPinRescue.broken_missing_post_window_b_weak_drain_dangles_counterexample" \
    "HelixPinRescue.offheap_immutable_single_raw_ptr_prune_sound" \
    "HelixPinRescue.broken_drop_zero_raw_ptr_loses_post_ctor_inheap_pin_counterexample" \
    "HelixPinRescue.young_pin_bm_dirty_skip_clear_sound" \
    "HelixPinRescue.broken_clear_dirty_flag_on_conservative_keep_stale_bit_counterexample"
}

run_lean_2c_delta() {
  verify_lean_spec \
    "=== [2c/5] Lean 4 Unbounded Phase-4 Delta-to-RSet Demotion Proof (HelixDeltaDemotion.lean) ===" \
    "0" \
    "$DELTA_LEAN_SPEC" \
    "Lean 4 Delta-to-RSet Demotion proof PASSED (zero sorry, constructive Core/Std axioms only)." \
    "HelixDeltaDemotion.casDemote_preserves_dirty_order1" \
    "HelixDeltaDemotion.casDemote_preserves_dirty_order2" \
    "HelixDeltaDemotion.casDemote_quiet_youngOnly" \
    "HelixDeltaDemotion.delta_demotion_reachable_safe" \
    "HelixDeltaDemotion.delta_demotion_full_witness" \
    "HelixDeltaDemotion.delta_demotion_nonpinned_preempt_ygc_witness" \
    "HelixDeltaDemotion.delta_demotion_young_promo_witness" \
    "HelixDeltaDemotion.broken_young_promo_without_oldDelta_violates_inv1" \
    "HelixDeltaDemotion.delta_demotion_1c_multi_preempt_ygc_witness" \
    "HelixDeltaDemotion.delta_demotion_1c_zero_preempt_pruning_witness" \
    "HelixDeltaDemotion.broken_1c_missing_dual_mark_after_consumed_violates_inv2" \
    "HelixDeltaDemotion.broken_1c_cset_zero_sets_consumed_violates_inv2" \
    "HelixDeltaDemotion.young_full_scan_reachable_safe" \
    "HelixDeltaDemotion.young_full_scan_zero_stw_card_writes" \
    "HelixDeltaDemotion.young_full_scan_full_witness" \
    "HelixDeltaDemotion.broken_deferred_ignores_full_scan_misses_cset_edge" \
    "HelixDeltaDemotion.broken_young_bitmap_only_clear_leaks_tenured_flag" \
    "HelixDeltaDemotion.skip_cset_zero_tenured_old_card_safety" \
    "HelixDeltaDemotion.verified_card_scan_reachable_safe" \
    "HelixDeltaDemotion.verified_card_scan_steady_state_zero_walks" \
    "HelixDeltaDemotion.verified_card_scan_corunning_quarantine_witness" \
    "HelixDeltaDemotion.broken_toctou_mismatch_corrupts_interior" \
    "HelixDeltaDemotion.broken_unpaired_zero_without_wait_reads_zeroed_bitmap" \
    "HelixDeltaDemotion.young_source_crdt_skip_preserves_phase4_completeness" \
    "HelixDeltaDemotion.broken_inplace_tenure_during_old_gc_misses_crdt_counterexample" \
    "HelixDeltaDemotion.crdt_bucket_partition_exact"
}

run_lean_2d_barriers() {
  verify_lean_spec \
    "=== [2d/5] Lean 4 Unbounded Compiler NIR Barrier Soundness Proof (HelixBarrierSoundness.lean) ===" \
    "0" \
    "$BARRIER_LEAN_SPEC" \
    "Lean 4 Compiler NIR Barrier Soundness proof PASSED (zero sorry, constructive Core/Std axioms only)." \
    "HelixBarrierSoundness.lvb_preserves_tospace" \
    "HelixBarrierSoundness.verified_step_preserves_invariants" \
    "HelixBarrierSoundness.verified_program_sound" \
    "HelixBarrierSoundness.missing_raw_to_ref_lvb_violates_tospace_counterexample" \
    "HelixBarrierSoundness.post_safepoint_fresh_elision_loses_card_and_satb_counterexample" \
    "HelixBarrierSoundness.cfg_fixpoint_implies_all_paths_sound" \
    "HelixBarrierSoundness.broken_non_rpo_single_pass_misses_card_counterexample" \
    "HelixBarrierSoundness.lvb_phi_merge_closed_sound" \
    "HelixBarrierSoundness.broken_open_phi_merge_violates_tospace_counterexample" \
    "HelixBarrierSoundness.tospace_valid_when_not_evac" \
    "HelixBarrierSoundness.combined_evac_mark_gate_elides_lvb_and_satb_sound" \
    "HelixBarrierSoundness.safepoint_free_call_preserves_gate_and_invariants" \
    "HelixBarrierSoundness.evac_only_gate_unsound_for_satb_elision_counterexample" \
    "HelixBarrierSoundness.prestrip_rce_no_duplicate_writes_and_midstrip_counterexample" \
    "HelixBarrierSoundness.raw_compressed_eq_sound_when_not_evac" \
    "HelixBarrierSoundness.raw_compressed_slot_transfer_sound_when_idle" \
    "HelixBarrierSoundness.raw_compressed_eq_and_transfer_unsound_during_evac_counterexample" \
    "HelixBarrierSoundness.cluster_confined_pin_elision_sound" \
    "HelixBarrierSoundness.unpinned_loop_carried_enc_across_strip_safepoint_stale_counterexample" \
    "HelixBarrierSoundness.single_null_branch_decode_equiv" \
    "HelixBarrierSoundness.bitvec32_add_toInt_no_overflow" \
    "HelixBarrierSoundness.counted_ine_and_affine_strip_rce_bitvec_sound" \
    "HelixBarrierSoundness.mutLoopIter_eq_slowChecked_when_in_bounds" \
    "HelixBarrierSoundness.affine_rce_32bit_guard_overflow_counterexample" \
    "HelixBarrierSoundness.lazy_sunk_compressed_decode_sound" \
    "HelixBarrierSoundness.sunk_nonnull_decode_on_nonzero_or_nonnull_target_sound" \
    "HelixBarrierSoundness.sunk_nonnull_decode_unsound_when_target_nullable_counterexample" \
    "HelixBarrierSoundness.sunk_decode_across_safepoint_unsound_counterexample" \
    "HelixBarrierSoundness.runCardEpochSteps_safepointFree" \
    "HelixBarrierSoundness.strip_hoisted_card_table_bias_sound" \
    "HelixBarrierSoundness.hoisted_card_table_bias_across_stw_swap_unsound_counterexample" \
    "HelixBarrierSoundness.bitvec32_sub_toInt_no_underflow" \
    "HelixBarrierSoundness.universal_interval_signed_affine_rce_bitvec_sound" \
    "HelixBarrierSoundness.counted_inclusive_and_strided_ascending_bitvec_sound" \
    "HelixBarrierSoundness.counted_descending_step_minus_one_bitvec_sound" \
    "HelixBarrierSoundness.inclusive_int32_max_overflow_counterexample" \
    "HelixBarrierSoundness.descending_int32_min_underflow_counterexample"
}

run_lean_2e_srq() {
  verify_lean_spec \
    "=== [2e/5] Lean 4 Unbounded 4x Super-Region Quad Contiguity & SWAR Proof (HelixSuperRegionQuads.lean) ===" \
    "0" \
    "$SRQ_LEAN_SPEC" \
    "Lean 4 4x Super-Region Quad Contiguity & SWAR proof PASSED (zero sorry, constructive Core/Std axioms only)." \
    "HelixSuperRegionQuads.swar_nibble_partition_exhaustive" \
    "HelixSuperRegionQuads.swar_u64_max_anchors_no_overflow" \
    "HelixSuperRegionQuads.swar_u64_three_way_partition" \
    "HelixSuperRegionQuads.single_alloc_preserves_full_quads_when_partial_exists" \
    "HelixSuperRegionQuads.broken_naive_laff_shatters_quad_despite_12_partial_free_counterexample" \
    "HelixSuperRegionQuads.longLived_alloc_preserves_untainted_quads" \
    "HelixSuperRegionQuads.broken_unsegregated_old_taints_pure_young_quad_counterexample" \
    "HelixSuperRegionQuads.single_alloc_complete_no_false_oom" \
    "HelixSuperRegionQuads.partial_alloc_preserves_clean_tail_quads" \
    "HelixSuperRegionQuads.broken_unpadded_tail_clobbers_shrink_tail_counterexample" \
    "HelixSuperRegionQuads.aligned_reclaim_prefix_never_splits_super_quad" \
    "HelixSuperRegionQuads.broken_unaligned_reclaim_prefix_splits_super_quad_counterexample" \
    "HelixSuperRegionQuads.dekker_skip_trap_arm_preserves_stw_exclusion" \
    "HelixSuperRegionQuads.trySuper_conc_gc_stalls_always_wait_for_span4" \
    "HelixSuperRegionQuads.trySuper_humongous_fallback_strictly_precedes_full_stw" \
    "HelixSuperRegionQuads.numa_super_quad_single_home_node" \
    "HelixSuperRegionQuads.numa_word_masks_periodic_all_topologies" \
    "HelixSuperRegionQuads.numa_mask_commutes_with_swar_quad_partition" \
    "HelixSuperRegionQuads.numa_socket_stripes_disjoint_and_exact_inverse" \
    "HelixSuperRegionQuads.delta_bundle_skip_zero_missed_cards"
}

run_lean_2f_gtfast() {
  verify_lean_spec \
    "=== [2f/5] Lean 4 Unbounded Green-Tea Fast-Path Soundness & Quantitative Headroom Proof (HelixGreenTeaFastPath.lean) ===" \
    "0" \
    "$GTFAST_LEAN_SPEC" \
    "Lean 4 Green-Tea Fast-Path proof PASSED (zero sorry, constructive Core/Std axioms only)." \
    "HelixGreenTeaFastPath.greenTea_bitmap_iff_usesGreenTeaSpan" \
    "HelixGreenTeaFastPath.old_leaf_iff_old_and_not_scannable" \
    "HelixGreenTeaFastPath.reachable_inv" \
    "HelixGreenTeaFastPath.reachable_fastPath_eq_baseline" \
    "HelixGreenTeaFastPath.broken_unfiltered_live_shortcircuit_counterexample" \
    "HelixGreenTeaFastPath.broken_reclaim_without_live_clear_counterexample" \
    "HelixGreenTeaFastPath.full_concurrent_fastpath_witness" \
    "HelixGreenTeaFastPath.visitRange_simd8_eq_scalar" \
    "HelixGreenTeaFastPath.inlineRtti_fast4_eq_scalar" \
    "HelixGreenTeaFastPath.sparseSpan_flat_eq_nested" \
    "HelixGreenTeaFastPath.strict_duplicate_edge_load_reduction" \
    "HelixGreenTeaFastPath.strict_region_working_set_compression" \
    "HelixGreenTeaFastPath.strict_simd8_visitor_call_reduction" \
    "HelixGreenTeaFastPath.strict_sparse_cross_word_prefetch_headroom" \
    "HelixGreenTeaFastPath.liveFirstFastGuard_eq_bitmapFirst"
}

run_lean_2g_elastic() {
  verify_lean_spec \
    "=== [2g/5] Lean 4 Unbounded Square-Wave Elastic Pacing, MemBalancer PI & Redline Snap-Back Proof (HelixElasticPacing.lean) ===" \
    "0" \
    "$ELASTIC_LEAN_SPEC" \
    "Lean 4 Elastic Pacing proof PASSED (zero sorry, constructive Core/Std axioms only)."
}

run_lean_2h_lazyvals() {
  verify_lean_spec \
    "=== [2h/5] Lean 4 Unbounded Unified LazyVals Deadlock-Freedom & Lost-Wakeup Proof (HelixLazyVals.lean) ===" \
    "0" \
    "$LAZYVALS_LEAN_SPEC" \
    "Lean 4 Unified LazyVals proof PASSED (zero sorry, constructive Core/Std axioms only)." \
    "HelixLazyVals.unified_v1_v2_state_bijection" \
    "HelixLazyVals.state_encode_decode_roundtrip" \
    "HelixLazyVals.lazyvals_reachable_safe" \
    "HelixLazyVals.no_stranded_waiters_after_wake" \
    "HelixLazyVals.acyclic_wait_graph_deadlock_free" \
    "HelixLazyVals.scala2_this_sync_deadlock_counterexample" \
    "HelixLazyVals.contended_exception_rollback_and_collision_witness" \
    "HelixLazyVals.broken_missing_unmanaged_gc_deadlock_counterexample" \
    "HelixLazyVals.broken_missing_dekker_lost_wakeup_counterexample"
}

if [[ "$MODE" == "lean-only" ]]; then
  ALL_LEAN_FUNCS=(run_lean_1_safety run_lean_2_workspan run_lean_2b_pin run_lean_2c_delta run_lean_2d_barriers run_lean_2e_srq run_lean_2f_gtfast run_lean_2g_elastic run_lean_2h_lazyvals)
  ALL_LEAN_KEYS=(safety:HelixConcurrentGC workspan:HelixWorkSpan pin:HelixPinRescue delta:HelixDeltaDemotion barriers:HelixBarrierSoundness srq:HelixSuperRegionQuads gtfast:HelixGreenTeaFastPath elastic:HelixElasticPacing lazyvals:HelixLazyVals)
  LEAN_FUNCS=()
  if [[ -n "$LEAN_FILTER" ]]; then
    _lf_lc="$(printf '%s' "$LEAN_FILTER" | tr '[:upper:]' '[:lower:]')"
    for ((li = 0; li < ${#ALL_LEAN_FUNCS[@]}; li++)); do
      _lk_lc="$(printf '%s' "${ALL_LEAN_KEYS[$li]}" | tr '[:upper:]' '[:lower:]')"
      if [[ "$_lk_lc" == *"$_lf_lc"* ]]; then
        LEAN_FUNCS+=("${ALL_LEAN_FUNCS[$li]}")
      fi
    done
    if [[ "${#LEAN_FUNCS[@]}" -eq 0 ]]; then
      echo "ERROR: --lean-filter='${LEAN_FILTER}' matched 0 Lean modules (available: ${ALL_LEAN_KEYS[*]})." >&2
      exit 2
    fi
  else
    LEAN_FUNCS=("${ALL_LEAN_FUNCS[@]}")
  fi
  if [[ "$MAX_FORMAL_JOBS" -le 1 || "${#LEAN_FUNCS[@]}" -le 1 ]]; then
    for fn in "${LEAN_FUNCS[@]}"; do
      "$fn"
    done
  else
    ACTIVE_SLOTS=()
    NEXT_LI=0
    FINISHED_LI=0
    lean_fail=0
    while [[ "$FINISHED_LI" -lt "${#LEAN_FUNCS[@]}" ]]; do
      while [[ "$NEXT_LI" -lt "${#LEAN_FUNCS[@]}" && "${#ACTIVE_PIDS[@]}" -lt "$MAX_FORMAL_JOBS" ]]; do
        li="$NEXT_LI"
        NEXT_LI=$((NEXT_LI + 1))
        ltmp="$FORMAL_RUN_DIR/tmp_lean_${li}"
        mkdir -p "$ltmp"
        llog="$FORMAL_RUN_DIR/lean_${li}.log"
        lrc="$FORMAL_RUN_DIR/lean_rc_${li}"
        rm -f "$lrc" "${lrc}.tmp"
        (
          set +e
          jrc=1
          publish_lean_rc() {
            printf '%s\n' "$jrc" > "${lrc}.tmp" 2>/dev/null && \
              mv -f "${lrc}.tmp" "$lrc" 2>/dev/null || true
          }
          trap publish_lean_rc EXIT
          trap 'jrc=143; exit 143' TERM
          ( set -e; TMPDIR="$ltmp" "${LEAN_FUNCS[$li]}" )
          jrc=$?
          exit "$jrc"
        ) >"$llog" 2>&1 &
        ACTIVE_PIDS+=("$!")
        ACTIVE_SLOTS+=("$li")
      done
      rem_p=()
      rem_s=()
      reaped=0
      for ((ai = 0; ai < ${#ACTIVE_PIDS[@]}; ai++)); do
        pid="${ACTIVE_PIDS[$ai]}"
        li="${ACTIVE_SLOTS[$ai]}"
        lrc="$FORMAL_RUN_DIR/lean_rc_${li}"
        if [[ -f "$lrc" ]] || is_pid_dead_or_zombie "$pid"; then
          set +e
          wait "$pid" 2>/dev/null
          wrc=$?
          set -e
          if [[ -f "$lrc" ]]; then
            jrc="$(cat "$lrc" 2>/dev/null || echo 1)"
          else
            jrc=$(( wrc != 0 ? wrc : 1 ))
          fi
          [[ "$jrc" != "0" ]] && lean_fail=1
          FINISHED_LI=$((FINISHED_LI + 1))
          reaped=1
        else
          rem_p+=("$pid")
          rem_s+=("$li")
        fi
      done
      ACTIVE_PIDS=(${rem_p[@]+"${rem_p[@]}"})
      ACTIVE_SLOTS=(${rem_s[@]+"${rem_s[@]}"})
      if [[ "$reaped" -eq 0 && "$FINISHED_LI" -lt "${#LEAN_FUNCS[@]}" ]]; then
        sleep 0.05 2>/dev/null || sleep 1
      fi
    done
    for ((li = 0; li < ${#LEAN_FUNCS[@]}; li++)); do
      [[ -f "$FORMAL_RUN_DIR/lean_${li}.log" ]] && cat "$FORMAL_RUN_DIR/lean_${li}.log"
    done
    if [[ "$lean_fail" -ne 0 ]]; then
      exit 1
    fi
  fi
  exit 0
fi

FORMAL_PY="$ROOT/target/Debug/formal-tools/z3-venv/bin/python"
if [[ ! -x "$FORMAL_PY" ]]; then
  FORMAL_PY="python3"
fi

# --- Check Java >= 21 for Apalache 0.63.0 ---
if ! command -v java >/dev/null 2>&1; then
  echo "ERROR: Java 21+ is required to run Apalache 0.63.0." >&2
  exit 1
fi
JAVA_VER_ALL="$(java -version 2>&1 || true)"
JAVA_VER_LINE="$(grep -E 'version "[0-9]+' <<<"$JAVA_VER_ALL" | head -n 1 || true)"
JAVA_MAJOR="$(sed -E 's/.*"([0-9]+)(\.[0-9]+)?.*/\1/' <<<"$JAVA_VER_LINE")"
case "$JAVA_MAJOR" in
  ''|*[!0-9]*|?????*)
    echo "ERROR: Unable to parse Java major version from 'java -version' output:" >&2
    echo "$JAVA_VER_ALL" >&2
    exit 1
    ;;
esac
JAVA_MAJOR=$((10#$JAVA_MAJOR))
if [[ "$JAVA_MAJOR" -lt 21 ]]; then
  echo "ERROR: Apalache 0.63.0 requires Java >= 21, found: $JAVA_VER_LINE" >&2
  exit 1
fi

# --- Locate Apalache 0.63.0 ---
if [[ "${APALACHE_BIN+x}" == "x" ]]; then
  if [[ -z "$APALACHE_BIN" || ! -f "$APALACHE_BIN" || ! -x "$APALACHE_BIN" ]]; then
    echo "ERROR: APALACHE_BIN is not an executable file: '${APALACHE_BIN}'." >&2
    exit 2
  fi
else
  for candidate in \
    "$ROOT/target/Debug/formal-tools/apalache-extract/apalache-0.63.0/bin/apalache-mc" \
    "$(command -v apalache-mc 2>/dev/null || true)"; do
    if [[ -n "$candidate" && -f "$candidate" && -x "$candidate" ]]; then
      APALACHE_BIN="$candidate"
      break
    fi
  done
fi

if [[ -z "${APALACHE_BIN:-}" || ! -f "$APALACHE_BIN" || ! -x "$APALACHE_BIN" ]]; then
  echo "ERROR: apalache-mc binary not found. Set APALACHE_BIN or install Apalache 0.63.0 under target/Debug/formal-tools/." >&2
  exit 1
fi

# Bound per-JVM heap and GC/JIT thread fan-out when running multiple Apalache JVMs.
# Use a script-scoped envvar so global sbt JVM_ARGS never silently inflates per-JVM RAM.
if [[ "$MEM_GIB" -le 8 ]]; then
  DEFAULT_APALACHE_JVM_ARGS="-Xmx1280m -XX:ActiveProcessorCount=2"
elif [[ "$MEM_GIB" -le 16 ]]; then
  DEFAULT_APALACHE_JVM_ARGS="-Xmx1536m -XX:ActiveProcessorCount=2"
else
  DEFAULT_APALACHE_JVM_ARGS="-Xmx2048m -XX:ActiveProcessorCount=2"
fi
APALACHE_JVM_ARGS="${HELIX_APALACHE_JVM_ARGS:-$DEFAULT_APALACHE_JVM_ARGS}"
APALACHE_VER_OUT="$(JVM_ARGS="$APALACHE_JVM_ARGS" "$APALACHE_BIN" version 2>&1 || true)"
if ! grep -qE '^0\.63\.' <<<"$APALACHE_VER_OUT"; then
  echo "ERROR: Expected Apalache 0.63.x at '$APALACHE_BIN', got: $APALACHE_VER_OUT" >&2
  exit 1
fi

AP_XMX_MIB=2048
_found_xmx=0
for _jvm_tok in $APALACHE_JVM_ARGS; do
  case "$_jvm_tok" in
    -Xmx*)
      _xmx_raw="${_jvm_tok#-Xmx}"
      if [[ "$_xmx_raw" =~ ^([0-9]+)([gGmMkK]?)$ ]]; then
        _xmx_n="${BASH_REMATCH[1]}"
        _xmx_u="${BASH_REMATCH[2]}"
        case "$_xmx_n" in
          ''|*[!0-9]*|????????????*)
            echo "ERROR: Invalid -Xmx token '$_jvm_tok' in HELIX_APALACHE_JVM_ARGS." >&2
            exit 2
            ;;
        esac
        case "$_xmx_u" in
          g|G) AP_XMX_MIB=$(( 10#$_xmx_n * 1024 )) ;;
          m|M) AP_XMX_MIB=$(( 10#$_xmx_n )) ;;
          k|K) AP_XMX_MIB=$(( (10#$_xmx_n + 1023) / 1024 )) ;;
          '')  AP_XMX_MIB=$(( (10#$_xmx_n + 1048575) / 1048576 )) ;;
        esac
        _found_xmx=1
      else
        echo "ERROR: Unparseable -Xmx flag '$_jvm_tok' in HELIX_APALACHE_JVM_ARGS." >&2
        exit 2
      fi
      ;;
  esac
done
if [[ "${HELIX_APALACHE_JVM_ARGS+x}" == "x" && "$_found_xmx" -eq 0 ]]; then
  echo "ERROR: Explicit HELIX_APALACHE_JVM_ARGS must include an explicit -Xmx<size> cap." >&2
  exit 2
fi
[[ "$AP_XMX_MIB" -lt 256 ]] && AP_XMX_MIB=256
AP_PER_JVM_GIB=$(( (AP_XMX_MIB + 1024 + 1023) / 1024 ))
[[ "$AP_PER_JVM_GIB" -lt 2 ]] && AP_PER_JVM_GIB=2

TSA_CLANG="$(helix_detect_clang 2>/dev/null || true)"
HAS_CLANG=0
if [[ -n "$TSA_CLANG" ]] && "$TSA_CLANG" --version 2>/dev/null | grep -qi clang; then
  HAS_CLANG=1
elif [[ "$REQUIRE_ALL_FORMAL" == "1" || "$REQUIRE_TSA" == "1" ]]; then
  echo "ERROR: clang not found for -Wthread-safety gate (REQUIRE_ALL_FORMAL=${REQUIRE_ALL_FORMAL}, REQUIRE_TSA=${REQUIRE_TSA})." >&2
  exit 1
fi

if [[ "${GENMC_BIN+x}" == "x" ]]; then
  if [[ -z "$GENMC_BIN" || ! -f "$GENMC_BIN" || ! -x "$GENMC_BIN" ]]; then
    echo "ERROR: GENMC_BIN is not an executable file: '${GENMC_BIN}'." >&2
    exit 2
  fi
fi
GENMC_RAN=0
GENMC_USES_DOCKER=0
GENMC_DOCKER_IMG="${GENMC_DOCKER_IMAGE:-genmc/genmc:latest}"
if [[ -n "${GENMC_BIN:-}" && -f "${GENMC_BIN:-}" && -x "${GENMC_BIN:-}" ]] || command -v genmc >/dev/null 2>&1; then
  GENMC_RAN=1
elif command -v docker >/dev/null 2>&1 && docker image inspect "$GENMC_DOCKER_IMG" >/dev/null 2>&1; then
  GENMC_RAN=1
  GENMC_USES_DOCKER=1
fi

AP_MEM_CAP=$(( MEM_GIB <= 8 ? 1 : (MEM_GIB <= 16 ? 2 : (MEM_GIB - 6) / AP_PER_JVM_GIB) ))
[[ "$AP_MEM_CAP" -lt 1 ]] && AP_MEM_CAP=1
if [[ "${PARSED_AP_JOBS:-}" != "" ]]; then
  MAX_APALACHE_JOBS="$PARSED_AP_JOBS"
else
  if [[ "$MAX_FORMAL_JOBS" -le 2 ]]; then
    MAX_APALACHE_JOBS=1
  elif [[ "$MAX_FORMAL_JOBS" -le 6 ]]; then
    MAX_APALACHE_JOBS=$(( MAX_FORMAL_JOBS / 2 ))
  else
    MAX_APALACHE_JOBS=$(( MAX_FORMAL_JOBS / 2 ))
    [[ "$MAX_APALACHE_JOBS" -lt 3 ]] && MAX_APALACHE_JOBS=3
    [[ "$MAX_APALACHE_JOBS" -gt 16 ]] && MAX_APALACHE_JOBS=16
  fi
fi
[[ "$MAX_APALACHE_JOBS" -gt "$AP_MEM_CAP" ]] && MAX_APALACHE_JOBS="$AP_MEM_CAP"
[[ "$MAX_APALACHE_JOBS" -gt "$MAX_FORMAL_JOBS" ]] && MAX_APALACHE_JOBS="$MAX_FORMAL_JOBS"
[[ "$MAX_APALACHE_JOBS" -lt 1 ]] && MAX_APALACHE_JOBS=1

# Sub-runner concurrency caps scale smoothly from small-RAM CI (<=8 GiB -> 1)
# up to large 196 GiB+ multi-socket servers while respecting MAX_FORMAL_JOBS.
if [[ "$MEM_GIB" -le 12 ]]; then
  DEFAULT_CBMC_SUB=1
  DEFAULT_CBMC_HEAVY=1
elif [[ "$MEM_GIB" -le 24 ]]; then
  DEFAULT_CBMC_SUB=2
  DEFAULT_CBMC_HEAVY=1
else
  CBMC_SUB_BY_MEM=$(( MEM_GIB / 6 ))
  CBMC_SUB_BY_CPU=$(( MAX_FORMAL_JOBS / 2 ))
  [[ "$CBMC_SUB_BY_CPU" -lt 4 ]] && CBMC_SUB_BY_CPU=4
  DEFAULT_CBMC_SUB="$CBMC_SUB_BY_CPU"
  [[ "$DEFAULT_CBMC_SUB" -gt "$CBMC_SUB_BY_MEM" ]] && DEFAULT_CBMC_SUB="$CBMC_SUB_BY_MEM"
  [[ "$DEFAULT_CBMC_SUB" -gt 32 ]] && DEFAULT_CBMC_SUB=32
  DEFAULT_CBMC_HEAVY=$(( MEM_GIB / 10 ))
  [[ "$DEFAULT_CBMC_HEAVY" -gt 16 ]] && DEFAULT_CBMC_HEAVY=16
fi
[[ "$DEFAULT_CBMC_SUB" -gt "$MAX_FORMAL_JOBS" ]] && DEFAULT_CBMC_SUB="$MAX_FORMAL_JOBS"
[[ "$DEFAULT_CBMC_SUB" -lt 1 ]] && DEFAULT_CBMC_SUB=1
[[ "$DEFAULT_CBMC_HEAVY" -gt "$PCORES" ]] && DEFAULT_CBMC_HEAVY="$PCORES"
[[ "$DEFAULT_CBMC_HEAVY" -gt "$DEFAULT_CBMC_SUB" ]] && DEFAULT_CBMC_HEAVY="$DEFAULT_CBMC_SUB"
[[ "$DEFAULT_CBMC_HEAVY" -lt 1 ]] && DEFAULT_CBMC_HEAVY=1

CBMC_SUB_JOBS="${PARSED_CBMC_JOBS:-$DEFAULT_CBMC_SUB}"
[[ "$CBMC_SUB_JOBS" -gt "$MAX_FORMAL_JOBS" ]] && CBMC_SUB_JOBS="$MAX_FORMAL_JOBS"
[[ "$CBMC_SUB_JOBS" -lt 1 ]] && CBMC_SUB_JOBS=1
CBMC_SUB_HEAVY="${PARSED_CBMC_HEAVY:-$DEFAULT_CBMC_HEAVY}"
[[ "$CBMC_SUB_HEAVY" -gt "$PCORES" ]] && CBMC_SUB_HEAVY="$PCORES"
[[ "$CBMC_SUB_HEAVY" -gt "$CBMC_SUB_JOBS" ]] && CBMC_SUB_HEAVY="$CBMC_SUB_JOBS"
[[ "$CBMC_SUB_HEAVY" -lt 1 ]] && CBMC_SUB_HEAVY=1

GENMC_EFF_MEM="$MEM_GIB"
GENMC_EFF_CPU="$MAX_FORMAL_JOBS"
GENMC_MAX_CAP=16
if [[ "$GENMC_USES_DOCKER" -eq 1 ]]; then
  DOCKER_INFO_OUT="$(docker info --format '{{.NCPU}} {{.MemTotal}}' 2>/dev/null || true)"
  DOCKER_HOST_NCPU="$(awk '{print $1}' <<<"$DOCKER_INFO_OUT")"
  DOCKER_HOST_MEM_B="$(awk '{print $2}' <<<"$DOCKER_INFO_OUT")"
  case "$DOCKER_HOST_NCPU" in
    ''|*[!0-9]*|??????????*) DOCKER_HOST_NCPU=2 ;;
    *) DOCKER_HOST_NCPU=$((10#$DOCKER_HOST_NCPU)) ;;
  esac
  [[ "$DOCKER_HOST_NCPU" -lt 1 ]] && DOCKER_HOST_NCPU=1
  [[ "$GENMC_EFF_CPU" -gt "$DOCKER_HOST_NCPU" ]] && GENMC_EFF_CPU="$DOCKER_HOST_NCPU"
  DOCKER_HOST_MEM_MIB="$(helix_bytes_to_mib "${DOCKER_HOST_MEM_B:-0}")"
  if [[ "$DOCKER_HOST_MEM_MIB" -gt 0 ]]; then
    DOCKER_HOST_MEM_GIB=$(( (DOCKER_HOST_MEM_MIB + 192) / 1024 ))
    [[ "$DOCKER_HOST_MEM_GIB" -lt 1 ]] && DOCKER_HOST_MEM_GIB=1
    [[ "$GENMC_EFF_MEM" -gt "$DOCKER_HOST_MEM_GIB" ]] && GENMC_EFF_MEM="$DOCKER_HOST_MEM_GIB"
  fi
  if [[ "$(uname -m)" == "arm64" || "$(uname -m)" == "aarch64" ]]; then
    DOCKER_IMG_ARCH="$(docker image inspect --format '{{.Architecture}}' "$GENMC_DOCKER_IMG" 2>/dev/null || true)"
    if [[ "$DOCKER_IMG_ARCH" == "amd64" ]]; then
      GENMC_MAX_CAP=4
    fi
  fi
fi
DEFAULT_GENMC_SUB="$(helix_calc_ram_jobs "$GENMC_EFF_CPU" "$GENMC_EFF_MEM" 1 "$GENMC_MAX_CAP")"
GENMC_SUB_JOBS="${PARSED_GENMC_JOBS:-$DEFAULT_GENMC_SUB}"
[[ "$GENMC_SUB_JOBS" -gt "$MAX_FORMAL_JOBS" ]] && GENMC_SUB_JOBS="$MAX_FORMAL_JOBS"
[[ "$GENMC_SUB_JOBS" -lt 1 ]] && GENMC_SUB_JOBS=1

PACING_SUB_JOBS="${PARSED_PACING_JOBS:-$(helix_calc_ram_jobs "$MAX_FORMAL_JOBS" "$MEM_GIB" 4 4)}"
[[ "$PACING_SUB_JOBS" -gt "$MAX_FORMAL_JOBS" ]] && PACING_SUB_JOBS="$MAX_FORMAL_JOBS"
[[ "$PACING_SUB_JOBS" -lt 1 ]] && PACING_SUB_JOBS=1
HERD7_SUB_JOBS="${PARSED_HERD7_JOBS:-$(helix_calc_ram_jobs "$MAX_FORMAL_JOBS" "$MEM_GIB" 4 10)}"
[[ "$HERD7_SUB_JOBS" -gt "$MAX_FORMAL_JOBS" ]] && HERD7_SUB_JOBS="$MAX_FORMAL_JOBS"
[[ "$HERD7_SUB_JOBS" -lt 1 ]] && HERD7_SUB_JOBS=1
TSA_SUB_JOBS="${PARSED_TSA_JOBS:-$(helix_calc_ram_jobs "$MAX_FORMAL_JOBS" "$MEM_GIB" 4 16)}"
[[ "$TSA_SUB_JOBS" -gt "$MAX_FORMAL_JOBS" ]] && TSA_SUB_JOBS="$MAX_FORMAL_JOBS"
[[ "$TSA_SUB_JOBS" -lt 1 ]] && TSA_SUB_JOBS=1

# Pre-compile libhelix_policy at check-helix-pacing.py module-import time once before parallel DAG workers start.
"$FORMAL_PY" "$PACING_PY_GATE" --help >/dev/null

run_apalache_typecheck() {
  set +e
  local out
  out="$(JVM_ARGS="$APALACHE_JVM_ARGS" "$APALACHE_BIN" typecheck "$@" 2>&1)"
  local rc=$?
  set -e
  echo "$out"
  if [[ "$rc" -ne 0 ]]; then
    return "$rc"
  fi
  if ! grep -q "^Type checker \[OK\]" <<<"$out" || \
     ! grep -q "^EXITCODE: OK" <<<"$out"; then
    echo "ERROR: Apalache typecheck exited 0 without 'Type checker [OK]' and 'EXITCODE: OK'!" >&2
    return 1
  fi
}

run_apalache_model_check() {
  local mode_kind="$1"
  local expected_runs="$2"
  local expected_len="$3"
  shift 3
  set +e
  local out
  out="$(JVM_ARGS="$APALACHE_JVM_ARGS" "$APALACHE_BIN" "$mode_kind" "$@" 2>&1)"
  local rc=$?
  set -e
  echo "$out"
  if [[ "$rc" -ne 0 ]]; then
    return "$rc"
  fi
  if ! grep -q "^The outcome is: NoError" <<<"$out" || \
     ! grep -qE "^Checker reports no error up to computation length ${expected_len}([[:space:]]|$)" <<<"$out" || \
     ! grep -q "^EXITCODE: OK" <<<"$out"; then
    echo "ERROR: Apalache ${mode_kind} exited 0 without 'NoError' / exact length=${expected_len} confirmation!" >&2
    return 1
  fi
  if [[ "$mode_kind" == "simulate" && "$expected_runs" -ge 2 ]]; then
    local expected_first_left=$((expected_runs - 1))
    if ! grep -qE "^Symbolic runs left: ${expected_first_left}([[:space:]]|$)" <<<"$out" || \
       ! grep -qE "^Symbolic runs left: 1([[:space:]]|$)" <<<"$out"; then
      echo "ERROR: Apalache simulate did not complete all ${expected_runs} runs (vacuous/truncated simulation)!" >&2
      return 1
    fi
  fi
}

run_apalache_neg_witness() {
  local witness_inv="$1"
  shift
  set +e
  local out
  out="$(JVM_ARGS="$APALACHE_JVM_ARGS" "$APALACHE_BIN" check --inv="$witness_inv" "$@" 2>&1)"
  local rc=$?
  set -e
  echo "$out"
  if [[ "$rc" -ne 12 ]] || ! grep -q "^The outcome is: Error" <<<"$out"; then
    echo "ERROR: Apalache non-vacuity witness ${witness_inv} did not produce expected counterexample (rc=${rc}, expected 12 with 'The outcome is: Error')!" >&2
    return 1
  fi
}

run_stage_3_workspan() {
  echo "=== [3/5] Z3 SMT Adversarial Topology & 6-Topology Simulator ==="
  "$FORMAL_PY" "$WS_PY_GATE"
}

run_stage_4_pacing() {
  echo "=== [4/5] Layer 5 Pacing & Grouping DES + Hypothesis Fuzzer ==="
  if [[ "$MODE" == "quick" ]]; then
    PACING_JOBS="$PACING_SUB_JOBS" "$FORMAL_PY" "$PACING_PY_GATE" --quick
  else
    PACING_JOBS="$PACING_SUB_JOBS" "$FORMAL_PY" "$PACING_PY_GATE"
  fi
}

run_stage_4b_roofline() {
  echo "=== [4b/5] Microarchitecture Roofline, Cache-Line ABI & Hot-Path SIMD/MCA Gates ==="
  "$FORMAL_PY" "$ROOFLINE_PY_GATE"
}

run_stage_4b_mca() {
  PYTHON="$FORMAL_PY" "$MCA_SH_GATE"
}

run_optional_gate_with_marker() {
  local marker_name="$1"
  local skip_regex="$2"
  shift 2
  rm -f "$FORMAL_RUN_DIR/ran_${marker_name}"
  local out_log="$FORMAL_RUN_DIR/opt_${marker_name}.out"
  set +e
  "$@" >"$out_log" 2>&1
  local rc=$?
  set -e
  cat "$out_log"
  if [[ "$rc" -ne 0 ]]; then
    return "$rc"
  fi
  if ! grep -Eq "$skip_regex" "$out_log"; then
    touch "$FORMAL_RUN_DIR/ran_${marker_name}"
  fi
}

run_stage_4c_genmc() {
  echo "=== [4c/5] Layer 6 GenMC RC11/ARMv8 DPOR Weak-Memory Gate ==="
  if [[ "$MODE" == "quick" ]]; then
    run_optional_gate_with_marker "genmc" "Optional — Not Installed"       env GENMC_JOBS="$GENMC_SUB_JOBS" GENMC_MODELS="${GENMC_MODELS:-rc11}" "$GENMC_SH_GATE"
  else
    run_optional_gate_with_marker "genmc" "Optional — Not Installed"       env GENMC_JOBS="$GENMC_SUB_JOBS" GENMC_MODELS="${GENMC_MODELS:-rc11 arm8}" "$GENMC_SH_GATE"
  fi
}

run_stage_4d_tsa() {
  echo "=== [4d/5] Zero-Drift Compile-Time TSA, CBMC, Mixed-Size herd7 & libFuzzer Gates ==="
  rm -f "$FORMAL_RUN_DIR/ran_tsa"
  if [[ "$HAS_CLANG" -eq 1 ]]; then
    CC="$TSA_CLANG" HELIX_TSA_JOBS="$TSA_SUB_JOBS" "$TSA_SH_GATE"
    touch "$FORMAL_RUN_DIR/ran_tsa"
  else
    echo "  [Thread-Safety Gate] SKIPPED (clang not found; set REQUIRE_ALL_FORMAL=1 to fail-closed)."
  fi
}

run_stage_4d_cbmc() {
  run_optional_gate_with_marker "cbmc" "Optional — Not Installed"     env CBMC_JOBS="$CBMC_SUB_JOBS" CBMC_HEAVY_JOBS="$CBMC_SUB_HEAVY" "$CBMC_SH_GATE"
}

run_stage_4d_herd7() {
  run_optional_gate_with_marker "herd7" "Optional — Not Installed"     env HERD7_JOBS="$HERD7_SUB_JOBS" "$HERD7_SH_GATE"
}

run_stage_4d_fuzz_wide() {
  if [[ "$MODE" == "quick" ]]; then
    run_optional_gate_with_marker "fuzz_wide" "Optional — Not Installed"       env FUZZ_RUNS="${FUZZ_RUNS:-200}" "$LIBFUZZER_SH_GATE"
  else
    run_optional_gate_with_marker "fuzz_wide" "Optional — Not Installed"       env FUZZ_RUNS="${FUZZ_RUNS:-400}" "$LIBFUZZER_SH_GATE"
  fi
}

run_stage_4d_fuzz_compressed() {
  run_optional_gate_with_marker "fuzz_comp" "Optional — Not Installed"     env FUZZ_RUNS="${FUZZ_RUNS:-400}" "$LIBFUZZER_SH_GATE" --compressed
}

run_stage_5a_safety_check() {
  echo "=== [5a/5] Apalache Symbolic Safety Check (Java $JAVA_MAJOR, length=$APALACHE_LENGTH) ==="
  JVM_ARGS="$APALACHE_JVM_ARGS" "$APALACHE_BIN" version
  run_apalache_typecheck --out-dir="$FORMAL_RUN_DIR/typecheck" "$TLA_SPEC"
  run_apalache_model_check check 1 "$APALACHE_LENGTH" \
    --out-dir="$FORMAL_RUN_DIR/check" \
    --config="$TLA_CFG" \
    --smt-encoding=arrays \
    --length="$APALACHE_LENGTH" \
    "$TLA_SPEC"
}

# Apalache 0.63.0 `simulate` initializes fresh per-JVM OS entropy (no fixed seed
# 0), so running N parallel shards of (40 / N) runs explores 40 independent
# randomized symbolic executions of length 24, verified non-vacuously via
# `Symbolic runs left: N-1` .. `Symbolic runs left: 1` + `The outcome is: NoError`.
run_stage_5b_safety_sim_shard() {
  local shard_idx="$1"
  local shard_total="$2"
  local shard_runs="$3"
  if [[ "$shard_idx" -eq 1 ]]; then
    echo "=== [5b/5] Apalache Deep Randomized Simulation (length=24, max-run=40, shards=${shard_total}) ==="
  fi
  run_apalache_model_check simulate "$shard_runs" 24 \
    --out-dir="$FORMAL_RUN_DIR/simulate-s${shard_idx}" \
    --config="$TLA_CFG" \
    --smt-encoding=arrays \
    --length=24 \
    --max-run="$shard_runs" \
    "$TLA_SPEC"
}

run_stage_5c_ws_check() {
  echo "=== [5c/5] Apalache Quantitative Min-Time-Advance Work-Span Check (length=$WORKSPAN_LENGTH) ==="
  run_apalache_typecheck --out-dir="$FORMAL_RUN_DIR/ws-typecheck" "$WS_TLA_SPEC"
  run_apalache_model_check check 1 "$WORKSPAN_LENGTH" \
    --out-dir="$FORMAL_RUN_DIR/ws-check" \
    --config="$WS_TLA_CFG" \
    --smt-encoding=arrays \
    --length="$WORKSPAN_LENGTH" \
    "$WS_TLA_SPEC"
}

run_stage_5d_pin_check() {
  echo "=== [5d/5] Apalache Symbolic Pin-Rescue & Recycled-Gap Check (length=$APALACHE_LENGTH) ==="
  run_apalache_typecheck --out-dir="$FORMAL_RUN_DIR/pin-typecheck" "$PIN_TLA_SPEC"
  run_apalache_model_check check 1 "$APALACHE_LENGTH" \
    --out-dir="$FORMAL_RUN_DIR/pin-check" \
    --config="$PIN_TLA_CFG" \
    --smt-encoding=arrays \
    --length="$APALACHE_LENGTH" \
    "$PIN_TLA_SPEC"
}

run_stage_5e_pin_sim() {
  echo "=== [5e/5] Apalache Randomized Pin-Rescue Simulation (length=20, max-run=30) ==="
  run_apalache_model_check simulate 30 20 \
    --out-dir="$FORMAL_RUN_DIR/pin-simulate" \
    --config="$PIN_TLA_CFG" \
    --smt-encoding=arrays \
    --length=20 \
    --max-run=30 \
    "$PIN_TLA_SPEC"
}

run_stage_5f_delta_check() {
  echo "=== [5f/5] Apalache Symbolic Phase-4 Delta-to-RSet Demotion Check (length=$APALACHE_LENGTH) ==="
  run_apalache_typecheck --out-dir="$FORMAL_RUN_DIR/delta-typecheck" "$DELTA_TLA_SPEC"
  run_apalache_model_check check 1 "$APALACHE_LENGTH" \
    --out-dir="$FORMAL_RUN_DIR/delta-check" \
    --config="$DELTA_TLA_CFG" \
    --smt-encoding=arrays \
    --length="$APALACHE_LENGTH" \
    "$DELTA_TLA_SPEC"
}

run_stage_5g_delta_sim_shard() {
  local shard_idx="$1"
  local shard_total="$2"
  local shard_runs="$3"
  if [[ "$shard_idx" -eq 1 ]]; then
    echo "=== [5g/5] Apalache Randomized Phase-4 Delta-to-RSet Simulation (length=20, max-run=30, shards=${shard_total}) ==="
  fi
  run_apalache_model_check simulate "$shard_runs" 20 \
    --out-dir="$FORMAL_RUN_DIR/delta-simulate-s${shard_idx}" \
    --config="$DELTA_TLA_CFG" \
    --smt-encoding=arrays \
    --length=20 \
    --max-run="$shard_runs" \
    "$DELTA_TLA_SPEC"
}

run_stage_5h_seplw_check() {
  echo "=== [5h/5] Apalache Symbolic Separate-LockWord Weak-Memory Handoff Check (length=$APALACHE_LENGTH) ==="
  run_apalache_typecheck --out-dir="$FORMAL_RUN_DIR/seplw-typecheck" "$SEPLW_TLA_SPEC"
  run_apalache_model_check check 1 "$APALACHE_LENGTH" \
    --out-dir="$FORMAL_RUN_DIR/seplw-check" \
    --config="$SEPLW_TLA_CFG" \
    --smt-encoding=arrays \
    --length="$APALACHE_LENGTH" \
    "$SEPLW_TLA_SPEC"
}

run_stage_5i_seplw_sim() {
  echo "=== [5i/5] Apalache Randomized Separate-LockWord Handoff Simulation (length=20, max-run=30) ==="
  run_apalache_model_check simulate 30 20 \
    --out-dir="$FORMAL_RUN_DIR/seplw-simulate" \
    --config="$SEPLW_TLA_CFG" \
    --smt-encoding=arrays \
    --length=20 \
    --max-run=30 \
    "$SEPLW_TLA_SPEC"
}

run_stage_5j_srq_check() {
  echo "=== [5j/5] Apalache Symbolic 4x Super-Region Quad Contiguity Check (length=$APALACHE_LENGTH) ==="
  run_apalache_typecheck --out-dir="$FORMAL_RUN_DIR/srq-typecheck" "$SRQ_TLA_SPEC"
  run_apalache_model_check check 1 "$APALACHE_LENGTH" \
    --out-dir="$FORMAL_RUN_DIR/srq-check" \
    --config="$SRQ_TLA_CFG" \
    --smt-encoding=arrays \
    --length="$APALACHE_LENGTH" \
    "$SRQ_TLA_SPEC"
}

run_stage_5k_srq_sim() {
  echo "=== [5k/5] Apalache Randomized 4x Super-Region Quad Simulation (length=20, max-run=30) ==="
  run_apalache_model_check simulate 30 20 \
    --out-dir="$FORMAL_RUN_DIR/srq-simulate" \
    --config="$SRQ_TLA_CFG" \
    --smt-encoding=arrays \
    --length=20 \
    --max-run=30 \
    "$SRQ_TLA_SPEC"
}

run_stage_5l_gtfast_check() {
  echo "=== [5l/5] Apalache Symbolic Green-Tea Fast-Path Equivalence & Quantitative Dominance Check (length=$APALACHE_LENGTH) ==="
  run_apalache_typecheck --out-dir="$FORMAL_RUN_DIR/gtfast-typecheck" "$GTFAST_TLA_SPEC"
  run_apalache_model_check check 1 "$APALACHE_LENGTH" \
    --out-dir="$FORMAL_RUN_DIR/gtfast-check" \
    --config="$GTFAST_TLA_CFG" \
    --smt-encoding=arrays \
    --length="$APALACHE_LENGTH" \
    "$GTFAST_TLA_SPEC"
}

run_stage_5m_gtfast_sim() {
  echo "=== [5m/5] Apalache Randomized Green-Tea Fast-Path Simulation (length=20, max-run=30) ==="
  run_apalache_model_check simulate 30 20 \
    --out-dir="$FORMAL_RUN_DIR/gtfast-simulate" \
    --config="$GTFAST_TLA_CFG" \
    --smt-encoding=arrays \
    --length=20 \
    --max-run=30 \
    "$GTFAST_TLA_SPEC"
}

run_stage_5n_elastic_check() {
  echo "=== [5n/5] Apalache Symbolic Elastic Square-Wave Pacing BMC + Unbounded Inductive Safety Check ==="
  run_apalache_typecheck --out-dir="$FORMAL_RUN_DIR/elastic-typecheck" "$ELASTIC_TLA_SPEC"
  run_apalache_model_check check 1 3 \
    --out-dir="$FORMAL_RUN_DIR/elastic-bmc" \
    --config="$ELASTIC_TLA_CFG" \
    --smt-encoding=arrays \
    --length=3 \
    "$ELASTIC_TLA_SPEC"
  run_apalache_model_check check 1 1 \
    --out-dir="$FORMAL_RUN_DIR/elastic-ind" \
    --init=IndInit \
    --inv=IndSafety \
    --smt-encoding=arrays \
    --length=1 \
    "$ELASTIC_TLA_SPEC"
}

run_stage_5o_elastic_sim() {
  echo "=== [5o/5] Apalache Randomized Elastic Square-Wave Pacing Simulation (length=20, max-run=30) ==="
  run_apalache_model_check simulate 30 20 \
    --out-dir="$FORMAL_RUN_DIR/elastic-simulate" \
    --config="$ELASTIC_TLA_CFG" \
    --smt-encoding=arrays \
    --length=20 \
    --max-run=30 \
    "$ELASTIC_TLA_SPEC"
}

run_stage_5p_loopver_check() {
  echo "=== [5p/5] Apalache Symbolic Loop-Versioning Read/Write Barrier, Raw-Compressed & Affine-RCE BMC + Unbounded Induction ==="
  run_apalache_typecheck --out-dir="$FORMAL_RUN_DIR/loopver-typecheck" "$LOOPVER_TLA_SPEC"
  run_apalache_model_check check 1 6 \
    --out-dir="$FORMAL_RUN_DIR/loopver-bmc" \
    --config="$LOOPVER_TLA_CFG" \
    --smt-encoding=arrays \
    --length=6 \
    "$LOOPVER_TLA_SPEC"
  run_apalache_model_check check 1 1 \
    --out-dir="$FORMAL_RUN_DIR/loopver-ind" \
    --init=IndInit \
    --inv=IndSafety \
    --smt-encoding=arrays \
    --length=1 \
    "$LOOPVER_TLA_SPEC"
  run_apalache_neg_witness NegWitness_FastWriteAndRawCopyReached \
    --out-dir="$FORMAL_RUN_DIR/loopver-neg-write" \
    --smt-encoding=arrays \
    --length=5 \
    "$LOOPVER_TLA_SPEC"
  run_apalache_neg_witness NegWitness_FastReadDuringConcurrentOldMarkReached \
    --out-dir="$FORMAL_RUN_DIR/loopver-neg-read" \
    --smt-encoding=arrays \
    --length=4 \
    "$LOOPVER_TLA_SPEC"
  run_apalache_neg_witness NegWitness_SunkHitDecodeAndDescendingStripReached \
    --out-dir="$FORMAL_RUN_DIR/loopver-neg-sunk-desc" \
    --smt-encoding=arrays \
    --length=5 \
    "$LOOPVER_TLA_SPEC"
}

run_stage_5q_loopver_sim() {
  echo "=== [5q/5] Apalache Randomized Loop-Versioning Simulation (length=20, max-run=30) ==="
  run_apalache_model_check simulate 30 20 \
    --out-dir="$FORMAL_RUN_DIR/loopver-simulate" \
    --config="$LOOPVER_TLA_CFG" \
    --smt-encoding=arrays \
    --length=20 \
    --max-run=30 \
    "$LOOPVER_TLA_SPEC"
}

run_stage_5r_direct_check() {
  echo "=== [5r/5] Apalache Symbolic Direct-Memory & External Pressure BMC Check ==="
  run_apalache_typecheck --out-dir="$FORMAL_RUN_DIR/direct-typecheck" "$DIRECT_TLA_SPEC"
  run_apalache_model_check check 1 8 \
    --out-dir="$FORMAL_RUN_DIR/direct-bmc" \
    --config="$DIRECT_TLA_CFG" \
    --smt-encoding=arrays \
    --length=8 \
    "$DIRECT_TLA_SPEC"
}

run_stage_5s_direct_sim() {
  echo "=== [5s/5] Apalache Randomized Direct-Memory & External Pressure Simulation (length=20, max-run=30) ==="
  run_apalache_model_check simulate 30 20 \
    --out-dir="$FORMAL_RUN_DIR/direct-simulate" \
    --config="$DIRECT_TLA_CFG" \
    --smt-encoding=arrays \
    --length=20 \
    --max-run=30 \
    "$DIRECT_TLA_SPEC"
}

if [[ "$MODE" == "tla-only" ]]; then
  _tf_lc="$(printf '%s' "$TLA_FILTER" | tr '[:upper:]' '[:lower:]')"
  _tla_matched=0
  if [[ "$_tf_lc" == "all" || "safety:helixconcurrentgc" == *"$_tf_lc"* ]]; then
    _tla_matched=$((_tla_matched + 1))
    run_stage_5a_safety_check
    run_stage_5b_safety_sim_shard 1 1 20
  fi
  if [[ "$_tf_lc" == "all" || "workspan:helixworkspan" == *"$_tf_lc"* ]]; then
    _tla_matched=$((_tla_matched + 1))
    run_stage_5c_ws_check
  fi
  if [[ "$_tf_lc" == "all" || "pin:helixpinrescue" == *"$_tf_lc"* ]]; then
    _tla_matched=$((_tla_matched + 1))
    run_stage_5d_pin_check
    run_stage_5e_pin_sim
  fi
  if [[ "$_tf_lc" == "all" || "delta:helixdeltademotion" == *"$_tf_lc"* ]]; then
    _tla_matched=$((_tla_matched + 1))
    run_stage_5f_delta_check
    run_stage_5g_delta_sim_shard 1 1 30
  fi
  if [[ "$_tf_lc" == "all" || "seplw:helixseparatelockword" == *"$_tf_lc"* ]]; then
    _tla_matched=$((_tla_matched + 1))
    run_stage_5h_seplw_check
    run_stage_5i_seplw_sim
  fi
  if [[ "$_tf_lc" == "all" || "srq:helixsuperregionquads" == *"$_tf_lc"* ]]; then
    _tla_matched=$((_tla_matched + 1))
    run_stage_5j_srq_check
    run_stage_5k_srq_sim
  fi
  if [[ "$_tf_lc" == "all" || "gtfast:helixgreenteafastpath" == *"$_tf_lc"* ]]; then
    _tla_matched=$((_tla_matched + 1))
    run_stage_5l_gtfast_check
    run_stage_5m_gtfast_sim
  fi
  if [[ "$_tf_lc" == "all" || "elastic:helixelasticpacing" == *"$_tf_lc"* ]]; then
    _tla_matched=$((_tla_matched + 1))
    run_stage_5n_elastic_check
    run_stage_5o_elastic_sim
  fi
  if [[ "$_tf_lc" == "all" || "loopver:helixloopversioning" == *"$_tf_lc"* ]]; then
    _tla_matched=$((_tla_matched + 1))
    run_stage_5p_loopver_check
    run_stage_5q_loopver_sim
  fi
  if [[ "$_tf_lc" == "all" || "direct:helixdirectmemory" == *"$_tf_lc"* ]]; then
    _tla_matched=$((_tla_matched + 1))
    run_stage_5r_direct_check
    run_stage_5s_direct_sim
  fi
  if [[ "$_tla_matched" -eq 0 ]]; then
    echo "ERROR: --tla-only='${TLA_FILTER}' matched 0 Apalache specs (available: safety, workspan, pin, delta, seplw, srq, gtfast, elastic, loopver, direct, all)." >&2
    exit 2
  fi
  echo "APALACHE TLA-ONLY CHECK PASSED (${_tla_matched} spec group(s), filter='${TLA_FILTER}')."
  exit 0
fi

# Sequential execution fallback (`--serial` / `FORMAL_SERIAL=1` / `FORMAL_JOBS=1`)
if [[ "$MAX_FORMAL_JOBS" -le 1 ]]; then
  run_lean_1_safety
  run_lean_2_workspan
  run_lean_2b_pin
  run_lean_2c_delta
  run_lean_2d_barriers
  run_lean_2e_srq
  run_lean_2f_gtfast
  run_lean_2g_elastic
  run_lean_2h_lazyvals
  run_stage_3_workspan
  run_stage_4_pacing
  run_stage_4b_roofline
  run_stage_4b_mca
  run_stage_4c_genmc
  run_stage_4d_tsa
  run_stage_4d_cbmc
  run_stage_4d_herd7
  run_stage_4d_fuzz_wide
  if [[ "$MODE" != "quick" ]]; then
    run_stage_4d_fuzz_compressed
  fi
  run_stage_5a_safety_check
  run_stage_5b_safety_sim_shard 1 1 40
  run_stage_5c_ws_check
  run_stage_5d_pin_check
  run_stage_5e_pin_sim
  run_stage_5f_delta_check
  run_stage_5g_delta_sim_shard 1 1 30
  run_stage_5h_seplw_check
  run_stage_5i_seplw_sim
  run_stage_5j_srq_check
  run_stage_5k_srq_sim
  run_stage_5l_gtfast_check
  run_stage_5m_gtfast_sim
  run_stage_5n_elastic_check
  run_stage_5o_elastic_sim
  run_stage_5p_loopver_check
  run_stage_5q_loopver_sim
  run_stage_5r_direct_check
  run_stage_5s_direct_sim
else
  # Register DAG tasks in canonical display order [1/5 .. 5g/5], then execute
  # in priority order under a weighted CPU budget + bounded concurrent JVM cap.
  DAG_NAME=()
  DAG_PRIO=()
  DAG_WEIGHT=()
  DAG_IS_APALACHE=()
  DAG_CMD_STR=()
  DAG_DONE=()
  DAG_COUNT=0

  register_dag_task() {
    local name="$1"
    local prio="$2"
    local weight="$3"
    local is_ap="$4"
    shift 4
    if [[ "$weight" -gt "$MAX_FORMAL_JOBS" ]]; then
      weight="$MAX_FORMAL_JOBS"
    fi
    [[ "$weight" -lt 1 ]] && weight=1
    DAG_NAME+=("$name")
    DAG_PRIO+=("$prio")
    DAG_WEIGHT+=("$weight")
    DAG_IS_APALACHE+=("$is_ap")
    DAG_CMD_STR+=("$(printf '%s\x1f' "$@")")
    DAG_DONE+=(0)
    DAG_COUNT=$((DAG_COUNT + 1))
  }

  # Match task weights 1-to-1 with sub-runner worker caps so concurrent fan-out
  # is bounded by MAX_FORMAL_JOBS without hidden oversubscription.
  GENMC_WEIGHT="$GENMC_SUB_JOBS"
  CBMC_WEIGHT="$CBMC_SUB_JOBS"
  PACING_WEIGHT="$PACING_SUB_JOBS"
  TSA_WEIGHT="$TSA_SUB_JOBS"
  HERD7_WEIGHT="$HERD7_SUB_JOBS"

  register_dag_task "1_lean_safety"      30 1 0 run_lean_1_safety
  register_dag_task "2_lean_workspan"    31 1 0 run_lean_2_workspan
  register_dag_task "2b_lean_pin"        32 1 0 run_lean_2b_pin
  register_dag_task "2c_lean_delta"      33 1 0 run_lean_2c_delta
  register_dag_task "2d_lean_barriers"   33 1 0 run_lean_2d_barriers
  register_dag_task "2e_lean_srq"        33 1 0 run_lean_2e_srq
  register_dag_task "2f_lean_gtfast"     33 1 0 run_lean_2f_gtfast
  register_dag_task "2g_lean_elastic"    33 1 0 run_lean_2g_elastic
  register_dag_task "2h_lean_lazyvals"   33 1 0 run_lean_2h_lazyvals
  register_dag_task "3_workspan_z3"      26 1 0 run_stage_3_workspan
  register_dag_task "4_pacing_des"       28 "$PACING_WEIGHT" 0 run_stage_4_pacing
  register_dag_task "4b_roofline"        27 1 0 run_stage_4b_roofline
  register_dag_task "4b_mca"             34 1 0 run_stage_4b_mca
  register_dag_task "4c_genmc_dpor"      10 "$GENMC_WEIGHT" 0 run_stage_4c_genmc
  register_dag_task "4d_clang_tsa"       37 "$TSA_WEIGHT" 0 run_stage_4d_tsa
  register_dag_task "4d_cbmc_real_c"     12 "$CBMC_WEIGHT" 0 run_stage_4d_cbmc
  register_dag_task "4d_herd7_armv8"     25 "$HERD7_WEIGHT" 0 run_stage_4d_herd7
  register_dag_task "4d_libfuzzer_wide"  35 1 0 run_stage_4d_fuzz_wide
  if [[ "$MODE" != "quick" ]]; then
    register_dag_task "4d_libfuzzer_comp" 36 1 0 run_stage_4d_fuzz_compressed
  fi
  register_dag_task "5a_tla_safety_chk"  22 1 1 run_stage_5a_safety_check
  SIM_SHARDS=$(( MAX_APALACHE_JOBS >= 8 ? 4 : (MAX_APALACHE_JOBS >= 3 ? 2 : 1) ))
  SIM_PER_SHARD=$(( 40 / SIM_SHARDS ))
  SIM_5B_INDICES=()
  for ((si = 1; si <= SIM_SHARDS; si++)); do
    sruns="$SIM_PER_SHARD"
    if [[ "$si" -eq "$SIM_SHARDS" ]]; then
      sruns=$(( 40 - SIM_PER_SHARD * (SIM_SHARDS - 1) ))
    fi
    SIM_5B_INDICES+=("$DAG_COUNT")
    register_dag_task "5b_tla_safety_sim_${si}of${SIM_SHARDS}" "$((18 + si))" 1 1 \
      run_stage_5b_safety_sim_shard "$si" "$SIM_SHARDS" "$sruns"
  done
  register_dag_task "5c_tla_workspan_chk" 15 1 1 run_stage_5c_ws_check
  register_dag_task "5d_tla_pin_chk"      45 1 1 run_stage_5d_pin_check
  register_dag_task "5e_tla_pin_sim"      44 1 1 run_stage_5e_pin_sim
  register_dag_task "5f_tla_delta_chk"    24 1 1 run_stage_5f_delta_check
  DSIM_SHARDS=$(( MAX_APALACHE_JOBS >= 8 ? 3 : (MAX_APALACHE_JOBS >= 4 ? 2 : 1) ))
  DSIM_PER_SHARD=$(( 30 / DSIM_SHARDS ))
  SIM_5G_INDICES=()
  for ((di = 1; di <= DSIM_SHARDS; di++)); do
    druns="$DSIM_PER_SHARD"
    if [[ "$di" -eq "$DSIM_SHARDS" ]]; then
      druns=$(( 30 - DSIM_PER_SHARD * (DSIM_SHARDS - 1) ))
    fi
    SIM_5G_INDICES+=("$DAG_COUNT")
    register_dag_task "5g_tla_delta_sim_${di}of${DSIM_SHARDS}" "$((39 + di))" 1 1 \
      run_stage_5g_delta_sim_shard "$di" "$DSIM_SHARDS" "$druns"
  done
  register_dag_task "5h_tla_seplw_chk"    23 1 1 run_stage_5h_seplw_check
  register_dag_task "5i_tla_seplw_sim"    46 1 1 run_stage_5i_seplw_sim
  register_dag_task "5j_tla_srq_chk"      24 1 1 run_stage_5j_srq_check
  register_dag_task "5k_tla_srq_sim"      47 1 1 run_stage_5k_srq_sim
  register_dag_task "5l_tla_gtfast_chk"   24 1 1 run_stage_5l_gtfast_check
  register_dag_task "5m_tla_gtfast_sim"   48 1 1 run_stage_5m_gtfast_sim
  register_dag_task "5n_tla_elastic_chk"  24 1 1 run_stage_5n_elastic_check
  register_dag_task "5o_tla_elastic_sim"  49 1 1 run_stage_5o_elastic_sim
  register_dag_task "5p_tla_loopver_chk"  24 1 1 run_stage_5p_loopver_check
  register_dag_task "5q_tla_loopver_sim"  50 1 1 run_stage_5q_loopver_sim
  register_dag_task "5r_tla_direct_chk"   24 1 1 run_stage_5r_direct_check
  register_dag_task "5s_tla_direct_sim"   51 1 1 run_stage_5s_direct_sim

  if [[ "$DAG_COUNT" -le 0 ]]; then
    echo "ERROR: zero formal DAG tasks registered!" >&2
    exit 1
  fi

  SCHED_ORDER=()
  DAG_KEYS=()
  for ((i = 0; i < DAG_COUNT; i++)); do
    DAG_KEYS+=("$(printf '%04d_%04d' "${DAG_PRIO[$i]}" "$i")")
  done
  while IFS= read -r key; do
    [[ -z "$key" ]] && continue
    idx_oct="${key#*_}"
    SCHED_ORDER+=("$((10#$idx_oct))")
  done < <(printf '%s\n' ${DAG_KEYS[@]+"${DAG_KEYS[@]}"} | LC_ALL=C sort)

  if [[ "${#SCHED_ORDER[@]}" -ne "$DAG_COUNT" ]]; then
    echo "ERROR: DAG schedule sort mismatch (${#SCHED_ORDER[@]} != ${DAG_COUNT})!" >&2
    exit 1
  fi

  DAG_START_S=$SECONDS
  echo "[FORMAL DAG] Parallel execution enabled (mode=${MODE}, mem=${MEM_GIB}GiB, budget=${MAX_FORMAL_JOBS}, apalache_jobs=${MAX_APALACHE_JOBS}, cbmc=${CBMC_SUB_JOBS}/${CBMC_SUB_HEAVY}, genmc=${GENMC_SUB_JOBS}, tasks=${DAG_COUNT})" >&2

  LAUNCHED=()
  for ((i = 0; i < DAG_COUNT; i++)); do
    LAUNCHED+=(0)
  done

  ACTIVE_PIDS=()
  ACTIVE_SLOTS=()
  ACTIVE_START=()
  USED_WEIGHT=0
  USED_APALACHE=0
  FINISHED_COUNT=0
  DAG_FAILED=0
  FAILED_TASK_IDX=-1

  while [[ "$FINISHED_COUNT" -lt "$DAG_COUNT" && "$DAG_FAILED" -eq 0 ]]; do
    launched_any=0
    for tidx in ${SCHED_ORDER[@]+"${SCHED_ORDER[@]}"}; do
      [[ "${LAUNCHED[$tidx]}" -eq 1 ]] && continue
      w="${DAG_WEIGHT[$tidx]}"
      is_ap="${DAG_IS_APALACHE[$tidx]}"
      if [[ "$is_ap" -eq 1 && "$USED_APALACHE" -ge "$MAX_APALACHE_JOBS" ]]; then
        continue
      fi
      if [[ "${#ACTIVE_PIDS[@]}" -gt 0 && $((USED_WEIGHT + w)) -gt "$MAX_FORMAL_JOBS" ]]; then
        continue
      fi
      LAUNCHED[$tidx]=1
      USED_WEIGHT=$((USED_WEIGHT + w))
      if [[ "$is_ap" -eq 1 ]]; then
        USED_APALACHE=$((USED_APALACHE + 1))
      fi
      raw_cmd="${DAG_CMD_STR[$tidx]}"
      cmd_arr=()
      while IFS= read -r -d $'\x1f' tok; do
        cmd_arr+=("$tok")
      done < <(printf '%s' "$raw_cmd")
      task_tmp="$FORMAL_RUN_DIR/tmp_task_${tidx}"
      mkdir -p "$task_tmp"
      log_file="$FORMAL_RUN_DIR/dag_${tidx}.log"
      rc_file="$FORMAL_RUN_DIR/rc_${tidx}"
      rm -f "$rc_file" "${rc_file}.tmp"
      echo "[FORMAL START] ${DAG_NAME[$tidx]} (weight=${w}, used=${USED_WEIGHT}/${MAX_FORMAL_JOBS})" >&2
      (
        set +e
        trc=1
        publish_dag_rc() {
          printf '%s\n' "$trc" > "${rc_file}.tmp" 2>/dev/null && \
            mv -f "${rc_file}.tmp" "$rc_file" 2>/dev/null || true
        }
        trap publish_dag_rc EXIT
        trap 'trc=143; exit 143' TERM
        ( set -e; TMPDIR="$task_tmp" "${cmd_arr[@]}" )
        trc=$?
        exit "$trc"
      ) >"$log_file" 2>&1 &
      ACTIVE_PIDS+=("$!")
      ACTIVE_SLOTS+=("$tidx")
      ACTIVE_START+=("$SECONDS")
      launched_any=1
    done

    next_pids=()
    next_slots=()
    next_starts=()
    reaped_any=0
    for ((ai = 0; ai < ${#ACTIVE_PIDS[@]}; ai++)); do
      pid="${ACTIVE_PIDS[$ai]}"
      tidx="${ACTIVE_SLOTS[$ai]}"
      tstart="${ACTIVE_START[$ai]}"
      rc_file="$FORMAL_RUN_DIR/rc_${tidx}"
      if [[ -f "$rc_file" ]] || is_pid_dead_or_zombie "$pid"; then
        set +e
        wait "$pid" 2>/dev/null
        wrc=$?
        set -e
        if [[ -f "$rc_file" ]]; then
          rc="$(cat "$rc_file" 2>/dev/null || echo 1)"
        else
          rc=$(( wrc != 0 ? wrc : 1 ))
        fi
        el=$((SECONDS - tstart))
        DAG_DONE[$tidx]=1
        FINISHED_COUNT=$((FINISHED_COUNT + 1))
        USED_WEIGHT=$((USED_WEIGHT - DAG_WEIGHT[$tidx]))
        if [[ "${DAG_IS_APALACHE[$tidx]}" -eq 1 ]]; then
          USED_APALACHE=$((USED_APALACHE - 1))
        fi
        reaped_any=1
        if [[ "$rc" != "0" ]]; then
          echo "[FORMAL FAIL in ${el}s] ${DAG_NAME[$tidx]} (rc=${rc})" >&2
          DAG_FAILED=1
          if [[ "$FAILED_TASK_IDX" -lt 0 ]]; then
            FAILED_TASK_IDX="$tidx"
          fi
        else
          echo "[FORMAL PASS in ${el}s] ${DAG_NAME[$tidx]} (${FINISHED_COUNT}/${DAG_COUNT})" >&2
        fi
      else
        next_pids+=("$pid")
        next_slots+=("$tidx")
        next_starts+=("$tstart")
      fi
    done
    ACTIVE_PIDS=(${next_pids[@]+"${next_pids[@]}"})
    ACTIVE_SLOTS=(${next_slots[@]+"${next_slots[@]}"})
    ACTIVE_START=(${next_starts[@]+"${next_starts[@]}"})

    if [[ "$DAG_FAILED" -ne 0 ]]; then
      terminate_active_pids
      break
    fi

    if [[ "$reaped_any" -eq 0 && "$launched_any" -eq 0 && "$FINISHED_COUNT" -lt "$DAG_COUNT" ]]; then
      sleep 0.15 2>/dev/null || sleep 1
    fi
  done

  # Replay captured logs in canonical stage order [1/5 .. 5g/5]; on failure,
  # also replay any partial in-flight sibling logs for forensic visibility.
  for ((i = 0; i < DAG_COUNT; i++)); do
    if [[ ( "${DAG_DONE[$i]}" -eq 1 || "$DAG_FAILED" -ne 0 ) && -f "$FORMAL_RUN_DIR/dag_${i}.log" ]]; then
      cat "$FORMAL_RUN_DIR/dag_${i}.log"
    fi
  done

  if [[ "$DAG_FAILED" -ne 0 || "$FINISHED_COUNT" -ne "$DAG_COUNT" ]]; then
    if [[ "$FAILED_TASK_IDX" -ge 0 ]]; then
      echo "=== [FORMAL DAG FAILURE] Stage '${DAG_NAME[$FAILED_TASK_IDX]}' failed ===" >&2
      if [[ -f "$FORMAL_RUN_DIR/dag_${FAILED_TASK_IDX}.log" ]]; then
        tail -n 60 "$FORMAL_RUN_DIR/dag_${FAILED_TASK_IDX}.log" >&2
      fi
    fi
    exit 1
  fi

  verify_sim_shards_distinct() {
    local label="$1"
    shift
    local idxs=("$@")
    local seqs=()
    local k s i j
    for k in "${idxs[@]}"; do
      s="$(grep -E '^Step [0-9]+: randomly picked transition #[0-9]+' "$FORMAL_RUN_DIR/dag_${k}.log" || true)"
      if [[ -z "$s" ]]; then
        echo "ERROR: ${label} simulation shard did not log non-empty random transition sequences!" >&2
        exit 1
      fi
      seqs+=("$s")
    done
    for ((i = 0; i < ${#seqs[@]}; i++)); do
      for ((j = i + 1; j < ${#seqs[@]}; j++)); do
        if [[ "${seqs[$i]}" == "${seqs[$j]}" ]]; then
          echo "ERROR: ${label} simulation shards explored identical transition sequences (vacuous shard entropy)!" >&2
          exit 1
        fi
      done
    done
  }
  if [[ "${#SIM_5B_INDICES[@]}" -ge 2 ]]; then
    verify_sim_shards_distinct "[5b/5]" "${SIM_5B_INDICES[@]}"
  fi
  if [[ "${#SIM_5G_INDICES[@]}" -ge 2 ]]; then
    verify_sim_shards_distinct "[5g/5]" "${SIM_5G_INDICES[@]}"
  fi

  DAG_TOTAL_S=$((SECONDS - DAG_START_S))
  echo "[FORMAL DAG] Completed all ${DAG_COUNT} verification tasks in ${DAG_TOTAL_S}s." >&2
fi

GENMC_RAN=0
[[ -f "$FORMAL_RUN_DIR/ran_genmc" ]] && GENMC_RAN=1
HERD7_RAN=0
[[ -f "$FORMAL_RUN_DIR/ran_herd7" ]] && HERD7_RAN=1
TSA_RAN=0
[[ -f "$FORMAL_RUN_DIR/ran_tsa" ]] && TSA_RAN=1
CBMC_RAN=0
[[ -f "$FORMAL_RUN_DIR/ran_cbmc" ]] && CBMC_RAN=1
LIBFUZZER_RAN=0
if [[ "$MODE" == "quick" ]]; then
  [[ -f "$FORMAL_RUN_DIR/ran_fuzz_wide" ]] && LIBFUZZER_RAN=1
else
  [[ -f "$FORMAL_RUN_DIR/ran_fuzz_wide" && -f "$FORMAL_RUN_DIR/ran_fuzz_comp" ]] && LIBFUZZER_RAN=1
fi

if [[ "$TSA_RAN" -eq 1 && "$CBMC_RAN" -eq 1 && "$LIBFUZZER_RAN" -eq 1 && "$GENMC_RAN" -eq 1 && "$HERD7_RAN" -eq 1 ]]; then
  echo "ALL HELIX GC 7-LAYER FORMAL SAFETY, QUANTITATIVE & WEAK-MEMORY CHECKS PASSED."
elif [[ "$TSA_RAN" -eq 1 && "$CBMC_RAN" -eq 1 && "$LIBFUZZER_RAN" -eq 1 ]]; then
  echo "WARNING [OPTIONAL WEAK-MEMORY TOOLS SKIPPED]: genmc_ran=${GENMC_RAN}, herd7_ran=${HERD7_RAN} (pass REQUIRE_ALL_FORMAL=1 to fail-closed; separate-lockWord weak-memory handoff was verified via Lean 4 + Apalache TLA+ + CBMC real-C)." >&2
  echo "HELIX GC LAYERS 1-5 & REAL-C CBMC/TSA/LIBFUZZER PASSED (optional skipped: genmc_ran=${GENMC_RAN}, herd7_ran=${HERD7_RAN})."
else
  RAN_REAL_C=()
  SKIPPED_TOOLS=()
  if [[ "$TSA_RAN" -eq 1 ]]; then RAN_REAL_C+=("TSA"); else SKIPPED_TOOLS+=("TSA"); fi
  if [[ "$CBMC_RAN" -eq 1 ]]; then RAN_REAL_C+=("CBMC"); else SKIPPED_TOOLS+=("CBMC"); fi
  if [[ "$LIBFUZZER_RAN" -eq 1 ]]; then RAN_REAL_C+=("LIBFUZZER"); else SKIPPED_TOOLS+=("LIBFUZZER"); fi
  [[ "$GENMC_RAN" -eq 0 ]] && SKIPPED_TOOLS+=("GENMC")
  [[ "$HERD7_RAN" -eq 0 ]] && SKIPPED_TOOLS+=("HERD7")
  if [[ "${#RAN_REAL_C[@]}" -gt 0 ]]; then
    RAN_REAL_C_STR="$(IFS=/; echo "${RAN_REAL_C[*]}")"
    REAL_C_CLAUSE=" & REAL-C ${RAN_REAL_C_STR}"
  else
    REAL_C_CLAUSE=""
  fi
  SKIPPED_STR="$(IFS=,; echo "${SKIPPED_TOOLS[*]}")"
  echo "WARNING [OPTIONAL LAYER-6/7 FORMAL TOOLS SKIPPED]: tsa_ran=${TSA_RAN}, cbmc_ran=${CBMC_RAN}, libfuzzer_ran=${LIBFUZZER_RAN}, genmc_ran=${GENMC_RAN}, herd7_ran=${HERD7_RAN} (skipped: ${SKIPPED_STR}; INCOMPLETE Layer-6/7 coverage — pass REQUIRE_ALL_FORMAL=1 to fail-closed)." >&2
  echo "HELIX GC LAYERS 1-5${REAL_C_CLAUSE} VERIFIED [PARTIAL — SKIPPED OPTIONAL GATES: ${SKIPPED_STR}] (tsa_ran=${TSA_RAN}, cbmc_ran=${CBMC_RAN}, libfuzzer_ran=${LIBFUZZER_RAN}, genmc_ran=${GENMC_RAN}, herd7_ran=${HERD7_RAN})."
fi

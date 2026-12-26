#!/usr/bin/env bash
set -euo pipefail

# =============================================================================
# Helix GC Mixed-Size ARMv8 Weak-Memory Gate (`herd7`)
# =============================================================================
# Complements GenMC (same-size atomic accesses) by verifying Helix's mixed-size
# ARMv8 contracts under `herd7 -variant mixed -variant neon`:
#   1. 1-byte mutator `STRB` dirty mark vs 8-byte SWAR `LDR X` and true 128-bit
#      NEON `LDR Q0,[X1]` + `MOV X5,V0.D[1]` wide card scans
#   2. Concurrent non-STW 1-byte `STRB` vs adjacent 1-byte `CASAB(0->2)` + 8B
#      wide `LDR X` inside the same 8-byte card word
#   3. Concurrent non-STW 32-bit compressed 4-byte `CASAL W` vs adjacent 4-byte
#      `STLR W` + 8-byte `LDAR X` inside the same 8-byte Object[] word
#
#   - Gate A (Negative Self-Test): `*_broken.litmus` MUST report `Sometimes`
#     with both positive and negative witness counts >= 1.
#   - Gate B (Production Litmus):  `*_ok.litmus` MUST report `Never` with 0
#     violating witnesses and >= 1 valid executions explored.

unset RUN_DIR
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
HERD_DIR="$ROOT/nativelib/src/test/formal/helix/herd7"
REQUIRE_HERD7="${REQUIRE_HERD7:-${REQUIRE_ALL_FORMAL:-0}}"
case "$REQUIRE_HERD7" in
  0|1) ;;
  *) echo "ERROR: REQUIRE_HERD7/REQUIRE_ALL_FORMAL must be 0 or 1, got '$REQUIRE_HERD7'." >&2; exit 2 ;;
esac

HERD7_TIMEOUT_SEC="${HERD7_TIMEOUT_SEC:-120}"
case "$HERD7_TIMEOUT_SEC" in
  ''|*[!0-9]*|???????*) echo "ERROR: HERD7_TIMEOUT_SEC must be an integer in 1..86400, got '$HERD7_TIMEOUT_SEC'." >&2; exit 2 ;;
esac
HERD7_TIMEOUT_SEC=$((10#$HERD7_TIMEOUT_SEC))
if [[ "$HERD7_TIMEOUT_SEC" -lt 1 || "$HERD7_TIMEOUT_SEC" -gt 86400 ]]; then
  echo "ERROR: HERD7_TIMEOUT_SEC must be in 1..86400, got '$HERD7_TIMEOUT_SEC'." >&2
  exit 2
fi

detect_effective_cpus() {
  local host_cpu
  host_cpu="$(sysctl -n hw.ncpu 2>/dev/null || nproc 2>/dev/null || echo 4)"
  case "$host_cpu" in ''|*[!0-9]*) host_cpu=4 ;; esac
  [[ "$host_cpu" -lt 1 ]] && host_cpu=1
  local cg_cpu=0
  if [[ -r /sys/fs/cgroup/cpu.max ]]; then
    local q p
    read -r q p < /sys/fs/cgroup/cpu.max 2>/dev/null || true
    case "${q:-}" in ''|max|*[!0-9]*|????????????*) q="" ;; esac
    case "${p:-}" in ''|*[!0-9]*|????????????*) p="" ;; esac
    if [[ -n "$q" && -n "$p" ]] && [[ "$((10#$q))" -gt 0 && "$((10#$p))" -gt 0 ]]; then
      cg_cpu=$(( (10#$q + 10#$p - 1) / 10#$p ))
    fi
  elif [[ -r /sys/fs/cgroup/cpu/cpu.cfs_quota_us && -r /sys/fs/cgroup/cpu/cpu.cfs_period_us ]]; then
    local q1 p1
    q1="$(tr -d '[:space:]' < /sys/fs/cgroup/cpu/cpu.cfs_quota_us 2>/dev/null || true)"
    p1="$(tr -d '[:space:]' < /sys/fs/cgroup/cpu/cpu.cfs_period_us 2>/dev/null || true)"
    case "$q1" in ''|-*|*[!0-9]*|????????????*) q1="" ;; esac
    case "$p1" in ''|*[!0-9]*|????????????*) p1="" ;; esac
    if [[ -n "$q1" && -n "$p1" ]] && [[ "$((10#$q1))" -gt 0 && "$((10#$p1))" -gt 0 ]]; then
      cg_cpu=$(( (10#$q1 + 10#$p1 - 1) / 10#$p1 ))
    fi
  fi
  if [[ "$cg_cpu" -ge 1 && "$cg_cpu" -lt "$host_cpu" ]]; then
    host_cpu="$cg_cpu"
  fi
  echo "$host_cpu"
}

NCPU="$(detect_effective_cpus)"
if [[ "${HERD7_JOBS+x}" == "x" ]]; then
  case "$HERD7_JOBS" in
    ''|*[!0-9]*|??????????*) echo "ERROR: HERD7_JOBS must be an integer in 1..256, got '$HERD7_JOBS'." >&2; exit 2 ;;
  esac
  MAX_JOBS=$((10#$HERD7_JOBS))
  if [[ "$MAX_JOBS" -lt 1 || "$MAX_JOBS" -gt 256 ]]; then
    echo "ERROR: HERD7_JOBS must be in 1..256, got '$HERD7_JOBS'." >&2
    exit 2
  fi
else
  MAX_JOBS=$(( NCPU > 8 ? 8 : NCPU ))
  [[ "$MAX_JOBS" -lt 1 ]] && MAX_JOBS=1
fi

if [[ "${HERD7_BIN+x}" == "x" ]]; then
  if [[ -z "$HERD7_BIN" || ! -f "$HERD7_BIN" || ! -x "$HERD7_BIN" ]]; then
    echo "ERROR: Explicit HERD7_BIN='$HERD7_BIN' is not an executable file." >&2
    exit 2
  fi
else
  HERD7_BIN="$(command -v herd7 2>/dev/null || true)"
  if [[ -z "$HERD7_BIN" && -f "$HOME/.opam/default/bin/herd7" && -x "$HOME/.opam/default/bin/herd7" ]]; then
    HERD7_BIN="$HOME/.opam/default/bin/herd7"
  fi
fi

if [[ -z "$HERD7_BIN" || ! -f "$HERD7_BIN" || ! -x "$HERD7_BIN" ]]; then
  if [[ "$REQUIRE_HERD7" == "1" ]]; then
    echo "ERROR: herd7 not found (install via 'opam install herdtools7' or set HERD7_BIN)." >&2
    exit 1
  fi
  echo "=== [herd7 Mixed-Size Gate] Optional — Not Installed (skip; set REQUIRE_HERD7=1 to fail-closed) ==="
  exit 0
fi

NEG_FILES=()
for f in "$HERD_DIR"/*_broken.litmus; do
  [[ -e "$f" ]] || continue
  NEG_FILES+=("$f")
done
if [[ "${#NEG_FILES[@]}" -eq 0 ]]; then
  echo "FAIL [herd7 Gate A]: no *_broken.litmus files found in $HERD_DIR!" >&2
  exit 1
fi

POS_FILES=()
for f in "$HERD_DIR"/*_ok.litmus; do
  [[ -e "$f" ]] || continue
  POS_FILES+=("$f")
done
if [[ "${#POS_FILES[@]}" -eq 0 ]]; then
  echo "FAIL [herd7 Gate B]: no *_ok.litmus files found in $HERD_DIR!" >&2
  exit 1
fi

echo "=== [herd7 Mixed-Size ARMv8 Gate] $("$HERD7_BIN" -version 2>&1 | head -n 1) (jobs=$MAX_JOBS) ==="

LOG_DIR=""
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

freeze_and_collect_tree() {
  local p="$1"
  if kill -STOP "$p" 2>/dev/null; then
    wait_pid_stopped_bounded "$p"
  fi
  local children c
  children="$(pgrep -P "$p" 2>/dev/null || true)"
  for c in $children; do
    freeze_and_collect_tree "$c"
  done
  TREE_PIDS+=("$p")
}

signal_process_tree() {
  local sig="$1"
  shift
  TREE_PIDS=()
  local root_p
  for root_p in "$@"; do
    freeze_and_collect_tree "$root_p"
  done
  local tp
  for tp in ${TREE_PIDS[@]+"${TREE_PIDS[@]}"}; do
    CLEANUP_TREE_PIDS+=("$tp")
    kill "-$sig" "$tp" 2>/dev/null || true
  done
  if [[ "$sig" != "KILL" ]]; then
    for tp in ${TREE_PIDS[@]+"${TREE_PIDS[@]}"}; do
      kill -CONT "$tp" 2>/dev/null || true
    done
  fi
}

cleanup_herd7() {
  [[ "$CLEANUP_DONE" -eq 1 ]] && return 0
  CLEANUP_DONE=1
  trap '' INT TERM
  trap - EXIT
  if [[ "${#ACTIVE_PIDS[@]}" -gt 0 ]]; then
    CLEANUP_TREE_PIDS=()
    signal_process_tree TERM "${ACTIVE_PIDS[@]}"
    local attempt alive p
    for attempt in 1 2 3 4 5 6 7 8 9 10; do
      alive=0
      for p in ${CLEANUP_TREE_PIDS[@]+"${CLEANUP_TREE_PIDS[@]}"}; do
        if ! is_pid_dead_or_zombie "$p"; then
          alive=1
          break
        fi
      done
      [[ "$alive" -eq 0 ]] && break
      sleep 0.1 2>/dev/null || sleep 1
    done
    local survivors=()
    for p in ${CLEANUP_TREE_PIDS[@]+"${CLEANUP_TREE_PIDS[@]}"}; do
      if ! is_pid_dead_or_zombie "$p"; then
        survivors+=("$p")
      fi
    done
    if [[ "${#survivors[@]}" -gt 0 ]]; then
      signal_process_tree KILL "${survivors[@]}"
    fi
    wait "${ACTIVE_PIDS[@]}" 2>/dev/null || true
    ACTIVE_PIDS=()
    CLEANUP_TREE_PIDS=()
  fi
  if [[ -n "$LOG_DIR" ]]; then
    rm -rf "$LOG_DIR"
    LOG_DIR=""
  fi
}
trap cleanup_herd7 EXIT
trap 'exit 130' INT
trap 'exit 143' TERM

mkdir -p "$ROOT/target/Debug/formal-runs"
LOG_DIR="$(mktemp -d "$ROOT/target/Debug/formal-runs/herd7_logs.XXXXXX")"
mkdir -p "$LOG_DIR/tmp_main"
export TMPDIR="$LOG_DIR/tmp_main"

run_herd7_neg() {
  local f="$1"
  set +e
  local out
  out="$("$HERD7_BIN" -variant mixed -variant neon "$f" 2>&1)"
  local rc=$?
  set -e
  if [[ "$rc" -ne 0 ]] || ! awk '
    /^Observation / {
      seen++
      if ($3 != "Sometimes" || ($4 + 0) < 1 || ($5 + 0) < 1) bad = 1
    }
    END { exit (seen >= 1 && !bad) ? 0 : 1 }
  ' <<<"$out"; then
    echo "FAIL [herd7 Gate A]: $(basename "$f") did not observe non-tautological 'Sometimes' with pos>=1 & neg>=1 (rc=$rc)!"
    echo "$out"
    return 1
  fi
  echo "  [Gate A Self-Test PASS] $(basename "$f") -> Sometimes (reordering detected)"
}

run_herd7_pos() {
  local f="$1"
  set +e
  local out
  out="$("$HERD7_BIN" -variant mixed -variant neon "$f" 2>&1)"
  local rc=$?
  set -e
  if [[ "$rc" -ne 0 ]] || ! awk '
    /^Observation / {
      seen++
      if ($3 != "Never" || ($4 + 0) != 0 || ($5 + 0) < 1) bad = 1
    }
    END { exit (seen >= 1 && !bad) ? 0 : 1 }
  ' <<<"$out"; then
    echo "FAIL [herd7 Gate B]: $(basename "$f") was NOT non-vacuous 'Never 0 >=1' (rc=$rc)!"
    echo "$out"
    return 1
  fi
  echo "  [Gate B PASS] $(basename "$f") -> Never (0 violations)"
}

TASK_KIND=()
TASK_FILE=()
for f in "${NEG_FILES[@]}"; do
  TASK_KIND+=("NEG")
  TASK_FILE+=("$f")
done
for f in "${POS_FILES[@]}"; do
  TASK_KIND+=("POS")
  TASK_FILE+=("$f")
done

TOTAL_TASKS="${#TASK_FILE[@]}"
ACTIVE_SLOTS=()
ACTIVE_STARTS=()
NEXT_IDX=0
FINISHED=0
FAIL=0

while [[ "$FINISHED" -lt "$TOTAL_TASKS" ]]; do
  while [[ "$NEXT_IDX" -lt "$TOTAL_TASKS" && "${#ACTIVE_PIDS[@]}" -lt "$MAX_JOBS" ]]; do
    idx="$NEXT_IDX"
    NEXT_IDX=$((NEXT_IDX + 1))
    kind="${TASK_KIND[$idx]}"
    lit="${TASK_FILE[$idx]}"
    jtmp="$LOG_DIR/tmp_${idx}"
    mkdir -p "$jtmp"
    log_f="$LOG_DIR/job_${idx}.log"
    rc_f="$LOG_DIR/rc_${idx}"
    rm -f "$rc_f" "${rc_f}.tmp"
    (
      set +e
      jrc=1
      publish_herd7_rc() {
        printf '%s\n' "$jrc" > "${rc_f}.tmp" 2>/dev/null && \
          mv -f "${rc_f}.tmp" "$rc_f" 2>/dev/null || true
      }
      trap publish_herd7_rc EXIT
      trap 'jrc=143; exit 143' TERM
      if [[ "$kind" == "NEG" ]]; then
        ( set -e; TMPDIR="$jtmp" run_herd7_neg "$lit" )
      else
        ( set -e; TMPDIR="$jtmp" run_herd7_pos "$lit" )
      fi
      jrc=$?
      exit "$jrc"
    ) >"$log_f" 2>&1 &
    ACTIVE_PIDS+=("$!")
    ACTIVE_SLOTS+=("$idx")
    ACTIVE_STARTS+=("$SECONDS")
  done

  rem_pids=()
  rem_slots=()
  rem_starts=()
  reaped=0
  for ((ai = 0; ai < ${#ACTIVE_PIDS[@]}; ai++)); do
    pid="${ACTIVE_PIDS[$ai]}"
    slot="${ACTIVE_SLOTS[$ai]}"
    st_s="${ACTIVE_STARTS[$ai]}"
    rc_f="$LOG_DIR/rc_${slot}"
    timed_out=0
    if [[ ! -f "$rc_f" ]] && ! is_pid_dead_or_zombie "$pid"; then
      if [[ $((SECONDS - st_s)) -ge "$HERD7_TIMEOUT_SEC" ]]; then
        echo "FAIL [herd7]: $(basename "${TASK_FILE[$slot]}") timed out after ${HERD7_TIMEOUT_SEC}s!" >>"$LOG_DIR/job_${slot}.log"
        signal_process_tree KILL "$pid"
        timed_out=1
      fi
    fi
    if [[ "$timed_out" -eq 1 || -f "$rc_f" ]] || is_pid_dead_or_zombie "$pid"; then
      set +e
      wait "$pid" 2>/dev/null
      wrc=$?
      set -e
      if [[ "$timed_out" -eq 1 ]]; then
        jrc=124
      elif [[ -f "$rc_f" ]]; then
        jrc="$(cat "$rc_f" 2>/dev/null || echo 1)"
      else
        jrc=$(( wrc != 0 ? wrc : 1 ))
      fi
      if [[ "$jrc" != "0" ]]; then
        FAIL=1
      fi
      FINISHED=$((FINISHED + 1))
      reaped=1
    else
      rem_pids+=("$pid")
      rem_slots+=("$slot")
      rem_starts+=("$st_s")
    fi
  done
  ACTIVE_PIDS=(${rem_pids[@]+"${rem_pids[@]}"})
  ACTIVE_SLOTS=(${rem_slots[@]+"${rem_slots[@]}"})
  ACTIVE_STARTS=(${rem_starts[@]+"${rem_starts[@]}"})
  if [[ "$reaped" -eq 0 && "$FINISHED" -lt "$TOTAL_TASKS" ]]; then
    sleep 0.05 2>/dev/null || sleep 1
  fi
done

for ((i = 0; i < TOTAL_TASKS; i++)); do
  log_f="$LOG_DIR/job_${i}.log"
  rc_f="$LOG_DIR/rc_${i}"
  jrc="$(cat "$rc_f" 2>/dev/null || echo 1)"
  if [[ ! -f "$log_f" ]]; then
    echo "FAIL [herd7]: missing log for $(basename "${TASK_FILE[$i]}")!" >&2
    FAIL=1
  elif [[ "$jrc" != "0" ]]; then
    cat "$log_f" >&2
    FAIL=1
  else
    cat "$log_f"
  fi
done

if [[ "$FAIL" -ne 0 ]]; then
  exit 1
fi
echo "ALL HELIX GC MIXED-SIZE HERD7 GATES PASSED (${#NEG_FILES[@]} negative, ${#POS_FILES[@]} positive)."

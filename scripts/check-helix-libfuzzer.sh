#!/usr/bin/env bash
set -euo pipefail

# =============================================================================
# Helix GC Whitebox Coverage-Guided State Machine Fuzzer (`libFuzzer`) Gate
# =============================================================================
# Compiles `nativelib/src/test/formal/helix/fuzz/helix_state_fuzzer.c` against
# the real Helix GC runtime with `-fsanitize=fuzzer,address,undefined` strictly
# inside `target/Debug/formal-runs/libfuzzer/` (never `/tmp` or `/var/folders`).
#
# Usage:
#   ./scripts/check-helix-libfuzzer.sh [--compressed]
# Environment:
#   FUZZ_CC                  Compiler with libFuzzer (auto-detects LLVM clang)
#   FUZZ_RUNS                Number of coverage-guided runs (>= 1, default: 500)
#   FUZZ_MAX_TIME            Max wall-clock seconds (>= 1, default: 20)
#   FUZZ_INPUT_TIMEOUT       Per-input timeout seconds (>= 1, default: 15)
#   HELIX_FUZZ_SWARM_SEED    64-bit swarm feature-mask seed (default: FUZZ_SEED)
#   HELIX_FUZZ_REQUIRE_REACH Fail closed (`_Exit(86)`) if any subsystem
#                            milestone is unreached (default: 1 when FUZZ_RUNS>=64)
#   REQUIRE_LIBFUZZER=1      Fail closed if no libFuzzer-capable Clang is found.

COMPRESSED=0
for arg in "$@"; do
  case "$arg" in
    --compressed) COMPRESSED=1 ;;
    -h|--help)
      echo "Usage: $0 [--compressed]"
      exit 0
      ;;
    *)
      echo "Unknown option: $arg" >&2
      exit 2
      ;;
  esac
done

unset RUN_DIR
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
source "$ROOT/scripts/helix-host-resources.sh"
REQUIRE_LIBFUZZER="${REQUIRE_LIBFUZZER:-${REQUIRE_ALL_FORMAL:-0}}"
case "$REQUIRE_LIBFUZZER" in
  0|1) ;;
  *) echo "ERROR: REQUIRE_LIBFUZZER/REQUIRE_ALL_FORMAL must be 0 or 1, got '$REQUIRE_LIBFUZZER'." >&2; exit 2 ;;
esac

FUZZ_RUNS="${FUZZ_RUNS:-500}"
FUZZ_MAX_TIME="${FUZZ_MAX_TIME:-20}"
FUZZ_INPUT_TIMEOUT="${FUZZ_INPUT_TIMEOUT:-15}"
FUZZ_SEED="${FUZZ_SEED:-20261224}"
for _fv_name in FUZZ_RUNS FUZZ_MAX_TIME FUZZ_INPUT_TIMEOUT; do
  _fv_val="${!_fv_name}"
  case "$_fv_val" in
    ''|*[!0-9]*|??????????*)
      echo "ERROR: ${_fv_name} must be a positive integer, got '$_fv_val'." >&2
      exit 2
      ;;
  esac
  if [[ "$((10#$_fv_val))" -lt 1 ]]; then
    echo "ERROR: ${_fv_name} must be >= 1 (0 means unbounded in libFuzzer), got '$_fv_val'." >&2
    exit 2
  fi
done
case "$FUZZ_SEED" in
  ''|*[!0-9]*|???????????*)
    echo "ERROR: FUZZ_SEED must be a uint32 integer in 0..4294967295, got '$FUZZ_SEED'." >&2
    exit 2
    ;;
esac
if [[ "$((10#$FUZZ_SEED))" -gt 4294967295 ]]; then
  echo "ERROR: FUZZ_SEED must be <= 4294967295, got '$FUZZ_SEED'." >&2
  exit 2
fi

DEFAULT_REQ_REACH=0
if [[ "$((10#$FUZZ_RUNS))" -ge 64 ]]; then
  DEFAULT_REQ_REACH=1
fi
REQUIRE_REACH="${HELIX_FUZZ_REQUIRE_REACH:-$DEFAULT_REQ_REACH}"
SWARM_SEED="${HELIX_FUZZ_SWARM_SEED:-$FUZZ_SEED}"
DETECT_LEAKS="${HELIX_FUZZ_DETECT_LEAKS:-1}"
VERIFY_FLAG="${GC_HELIX_VERIFY:-1}"
CHECKMARK_FLAG="${GC_HELIX_CHECKMARK:-1}"
for _bf_pair in "HELIX_FUZZ_DETECT_LEAKS:$DETECT_LEAKS" "GC_HELIX_VERIFY:$VERIFY_FLAG" "GC_HELIX_CHECKMARK:$CHECKMARK_FLAG" "HELIX_FUZZ_REQUIRE_REACH:$REQUIRE_REACH"; do
  _bf_k="${_bf_pair%%:*}"
  _bf_v="${_bf_pair#*:}"
  case "$_bf_v" in
    0|1) ;;
    *) echo "ERROR: ${_bf_k} must be 0 or 1, got '${_bf_v}'." >&2; exit 2 ;;
  esac
done

# Auto-detect a Clang with libFuzzer runtime (Homebrew LLVM on macOS, or Clang on Linux)
if [[ "${FUZZ_CC+x}" == "x" ]]; then
  if [[ -z "$FUZZ_CC" || ! -f "$FUZZ_CC" || ! -x "$FUZZ_CC" ]]; then
    echo "ERROR: Explicit FUZZ_CC='$FUZZ_CC' is not an executable compiler." >&2
    exit 2
  fi
else
  FUZZ_CC=""
  for cand in \
    /opt/homebrew/opt/llvm/bin/clang \
    /usr/local/opt/llvm/bin/clang \
    "$(command -v clang-19 2>/dev/null || true)" \
    "$(command -v clang-18 2>/dev/null || true)" \
    "$(command -v clang-17 2>/dev/null || true)" \
    "$(command -v clang-16 2>/dev/null || true)" \
    "$(command -v clang 2>/dev/null || true)"; do
    if [[ -n "$cand" && -f "$cand" && -x "$cand" ]]; then
      if "$cand" -x c -fsanitize=fuzzer -fsyntax-only /dev/null 2>/dev/null; then
        fuzzer_osx_path="$("$cand" --print-file-name=libclang_rt.fuzzer_osx.a 2>/dev/null || true)"
        res_dir="$("$cand" --print-resource-dir 2>/dev/null || true)"
        if [[ "$fuzzer_osx_path" == */* && -f "$fuzzer_osx_path" ]] || \
           { [[ -n "$res_dir" ]] && ls "$res_dir"/lib/*/*clang_rt.fuzzer[-_.]* >/dev/null 2>&1; }; then
          FUZZ_CC="$cand"
          break
        fi
      fi
    fi
  done
fi

if [[ -z "$FUZZ_CC" ]]; then
  if [[ "$REQUIRE_LIBFUZZER" == "1" ]]; then
    echo "ERROR: No Clang with libFuzzer runtime found (on macOS run 'brew install llvm')." >&2
    exit 1
  fi
  echo "=== [libFuzzer Gate] Optional — Not Installed (skip; set REQUIRE_LIBFUZZER=1 to fail-closed) ==="
  exit 0
fi

FUZZ_RUN_DIR="$ROOT/target/Debug/formal-runs/libfuzzer"
LABEL="wide"
EXTRA_FLAGS=()
if [[ "$COMPRESSED" -eq 1 ]]; then
  LABEL="compressed"
  EXTRA_FLAGS+=(-DSCALANATIVE_HELIX_COMPRESSED_REFS=1 -DSCALANATIVE_HELIX_COMPRESSED_SHIFT=3)
fi
CORPUS_DIR="$FUZZ_RUN_DIR/corpus_${LABEL}"
mkdir -p "$CORPUS_DIR"
if [[ -z "$(ls -A "$CORPUS_DIR" 2>/dev/null || true)" ]]; then
  PYTHON_SEED="$(helix_detect_python 2>/dev/null || command -v python3 || true)"
  if [[ -n "$PYTHON_SEED" ]]; then
    "$PYTHON_SEED" - "$CORPUS_DIR/seed_bootstrap.bin" <<'PY'
import sys
# Deterministic 54-byte multi-subsystem seed covering alloc, leaf, humongous,
# medium super-region, SATB+card store, Object[], arraycopy_refs, pin, weak
# slot, frame_hint, Young/Old/Full GC, verifyAllRoots, and explicit collect.
ops = [
    (0, 0, 0), (0, 1, 0), (3, 0, 1), (1, 0, 2), (2, 2, 1),
    (11, 3, 1), (4, 0, 0), (12, 1, 0), (10, 4, 1), (10, 5, 1),
    (14, 4, 5), (13, 0, 2), (6, 0, 0), (7, 0, 0), (8, 0, 0),
    (15, 0, 0), (9, 0, 0), (5, 2, 0),
]
buf = bytearray()
for op, a, b in ops:
    buf.extend((op, a, b))
open(sys.argv[1], "wb").write(bytes(buf))
PY
  fi
fi
LABEL_TMP_DIR="$(mktemp -d "$FUZZ_RUN_DIR/tmp_${LABEL}.XXXXXX")"
FUZZ_PID=""
CLEANUP_FUZZ_DONE=0
cleanup_fuzz_tmp() {
  [[ "$CLEANUP_FUZZ_DONE" -eq 1 ]] && return 0
  CLEANUP_FUZZ_DONE=1
  trap '' INT TERM
  trap - EXIT
  if [[ -n "$FUZZ_PID" ]] && kill -0 "$FUZZ_PID" 2>/dev/null; then
    kill -TERM "$FUZZ_PID" 2>/dev/null || true
    local _i
    for _i in 1 2 3 4 5 6 7 8 9 10; do
      kill -0 "$FUZZ_PID" 2>/dev/null || break
      sleep 0.1 2>/dev/null || sleep 1
    done
    if kill -0 "$FUZZ_PID" 2>/dev/null; then
      kill -KILL "$FUZZ_PID" 2>/dev/null || true
    fi
    wait "$FUZZ_PID" 2>/dev/null || true
  fi
  if [[ -n "${LABEL_TMP_DIR:-}" ]]; then
    rm -rf "$LABEL_TMP_DIR"
    LABEL_TMP_DIR=""
  fi
}
trap cleanup_fuzz_tmp EXIT
trap 'exit 130' INT
trap 'exit 143' TERM
export TMPDIR="$LABEL_TMP_DIR"
# Place binary inside LABEL_TMP_DIR so both $BIN and macOS ${BIN}.dSYM are wiped on EXIT.
BIN="$LABEL_TMP_DIR/helix_state_fuzzer_${LABEL}"

FOUND_GC_SRCS="$(find "$ROOT/nativelib/src/main/resources/scala-native/gc/helix" \
  "$ROOT/nativelib/src/main/resources/scala-native/gc/shared" \
  -name '*.c' | grep -v 'SafepointPollTrampoline' | LC_ALL=C sort)"
if [[ -z "$FOUND_GC_SRCS" ]]; then
  echo "ERROR: Failed to enumerate Helix GC C sources for libFuzzer build." >&2
  exit 1
fi

SRCS=(
  "$ROOT/nativelib/src/test/formal/helix/fuzz/helix_state_fuzzer.c"
  "$ROOT/nativelib/src/main/resources/scala-native/nativeMemory.c"
  "$ROOT/nativelib/src/main/resources/scala-native/staticRoots.c"
  "$ROOT/nativelib/src/main/resources/scala-native/staticSections.c"
)
while IFS= read -r src; do
  [[ -n "$src" ]] && SRCS+=("$src")
done <<<"$FOUND_GC_SRCS"

echo "=== [libFuzzer Gate ($LABEL)] Building with $FUZZ_CC ==="
SDK_FLAGS=()
if [[ "$(uname -s)" == "Darwin" ]] && command -v xcrun >/dev/null 2>&1; then
  SDK_FLAGS+=(-isysroot "$(xcrun --show-sdk-path)")
fi

LINK_LOG="$LABEL_TMP_DIR/fuzz_link.log"
if ! "$FUZZ_CC" -std=gnu11 -O1 -g -fno-omit-frame-pointer \
  -fsanitize=fuzzer,address,undefined -fno-sanitize-recover=all \
  -fsanitize-address-use-after-return=never \
  -Wall -Wextra -Werror -Wno-unused-parameter -Wno-sign-compare \
  -DSCALANATIVE_GC_HELIX -DSCALANATIVE_MULTITHREADING_ENABLED -DGC_ASSERTIONS \
  -DSCALANATIVE_GC_CONFIG_LOG_LEVEL=4 \
  -DSCALANATIVE_GC_CONFIG_TIME_RATIO=0.05 \
  -DSCALANATIVE_GC_CONFIG_MAX_FREE_RATIO=0.7 \
  -DSCALANATIVE_GC_CONFIG_FREE_RATIO=0.5 \
  -DSCALANATIVE_GC_CONFIG_SYNC_TIMEOUT_MS=5000 \
  -DSCALANATIVE_GC_CONFIG_SYNC_WARNING_INTERVAL_MS=1000 \
  -DSCALANATIVE_GC_CONFIG_STATS_ENABLED=0 \
  -DSCALANATIVE_GC_CONFIG_METRICS_ENABLED=0 \
  ${SDK_FLAGS[@]+"${SDK_FLAGS[@]}"} \
  ${EXTRA_FLAGS[@]+"${EXTRA_FLAGS[@]}"} \
  "-I$ROOT/nativelib/src/main/resources/scala-native" \
  "-I$ROOT/nativelib/src/main/resources/scala-native/gc" \
  "-I$ROOT/nativelib/src/main/resources/scala-native/gc/helix" \
  "${SRCS[@]}" -lpthread -lm -o "$BIN" >"$LINK_LOG" 2>&1; then
  cat "$LINK_LOG" >&2
  exit 1
fi
helix_check_linker_warnings "$LINK_LOG" "helix_state_fuzzer_${LABEL}"

if [[ "$(uname -s)" == "Darwin" ]] && command -v codesign >/dev/null 2>&1; then
  codesign --force --sign - "$BIN" >/dev/null 2>&1
fi

echo "=== [libFuzzer Gate ($LABEL)] Running $((10#$FUZZ_RUNS)) coverage-guided iterations (swarm_seed=$SWARM_SEED, require_reach=$REQUIRE_REACH) ==="
SYM_PATH="$(dirname "$FUZZ_CC")/llvm-symbolizer"
FUZZ_LEAK_FLAGS=()
ASAN_LEAK_OPT="$DETECT_LEAKS"
if [[ "$(uname -s)" == "Darwin" || "$DETECT_LEAKS" == "0" ]]; then
  FUZZ_LEAK_FLAGS+=(-detect_leaks=0)
  if [[ "$(uname -s)" == "Darwin" ]]; then
    if [[ "$(uname -m)" == "arm64" ]]; then
      # compiler-rt on Darwin arm64 omits LSan (CAN_SANITIZE_LEAKS=0); disable
      # detect_leaks cleanly and disclose ASan+UBSan+Checkmark coverage honestly.
      ASAN_LEAK_OPT=0
      echo "=== [libFuzzer Gate ($LABEL)] Darwin arm64: compiler-rt LSan unavailable; running ASan + UBSan + GC_HELIX_VERIFY=${VERIFY_FLAG} + GC_HELIX_CHECKMARK=${CHECKMARK_FLAG} ==="
    elif [[ "$DETECT_LEAKS" != "0" ]]; then
      echo "=== [libFuzzer Gate ($LABEL)] Darwin x86_64: skipping mid-process LSan (-detect_leaks=0); enforcing at-exit LSan (ASAN_OPTIONS=detect_leaks=${ASAN_LEAK_OPT}) ==="
    fi
  fi
fi
FUZZ_LOG="$LABEL_TMP_DIR/fuzz_run.log"
# Export inside a subshell and `exec "$BIN"` directly instead of invoking POSIX
# `env`: when `$ROOT` contains `=` (e.g. matrix workspaces like `os=linux` or
# `ttl=63d`), `env` parses `"$BIN"`, `"$CORPUS_DIR"`, and `-flag=val` options
# as `NAME=VALUE` assignments and exits 0 without executing `$BIN`.
(
  if [[ -x "$SYM_PATH" ]]; then
    export ASAN_SYMBOLIZER_PATH="$SYM_PATH"
  fi
  export GC_HELIX_VERIFY="$VERIFY_FLAG" \
         GC_HELIX_CHECKMARK="$CHECKMARK_FLAG" \
         HELIX_FUZZ_SWARM_SEED="$SWARM_SEED" \
         HELIX_FUZZ_REQUIRE_REACH="$REQUIRE_REACH" \
         ASAN_OPTIONS="detect_stack_use_after_return=0:detect_leaks=${ASAN_LEAK_OPT}"
  exec "$BIN" "$CORPUS_DIR" \
    -artifact_prefix="$FUZZ_RUN_DIR/${LABEL}-" \
    ${FUZZ_LEAK_FLAGS[@]+"${FUZZ_LEAK_FLAGS[@]}"} \
    -len_control=0 \
    -rss_limit_mb=4096 \
    -timeout="$((10#$FUZZ_INPUT_TIMEOUT))" \
    -runs="$((10#$FUZZ_RUNS))" -max_len=128 -max_total_time="$((10#$FUZZ_MAX_TIME))" -seed="$((10#$FUZZ_SEED))"
) >"$FUZZ_LOG" 2>&1 &
FUZZ_PID="$!"
set +e
wait "$FUZZ_PID"
FUZZ_RC=$?
set -e
FUZZ_PID=""
cat "$FUZZ_LOG"
if [[ "$FUZZ_RC" -ne 0 ]]; then
  exit "$FUZZ_RC"
fi
if ! grep -qE '^Done [1-9][0-9]* runs in ' "$FUZZ_LOG"; then
  echo "FAIL [libFuzzer Gate ($LABEL)]: fuzzer exited 0 without executing >= 1 non-vacuous run!" >&2
  exit 1
fi
if ! grep -qE '^\[HelixFuzzReach\] ' "$FUZZ_LOG"; then
  echo "FAIL [libFuzzer Gate ($LABEL)]: missing [HelixFuzzReach] summary line!" >&2
  exit 1
fi
if [[ "$REQUIRE_REACH" == "1" ]] && grep -E '^\[HelixFuzzReach\] ' "$FUZZ_LOG" | grep -qE ' (inputs|ops|young|old|full|barriers|large|weak_pin|nocache|sched)=0([[:space:]]|$)'; then
  echo "FAIL [libFuzzer Gate ($LABEL)]: vacuous milestone (=0) detected in [HelixFuzzReach]!" >&2
  exit 1
fi
echo "LIBFUZZER_GATE_${LABEL}_PASS"

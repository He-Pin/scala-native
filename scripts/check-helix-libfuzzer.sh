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
#   FUZZ_CC             Compiler with libFuzzer (auto-detects Homebrew LLVM clang)
#   FUZZ_RUNS           Number of coverage-guided runs (default: 500)
#   FUZZ_MAX_TIME       Max wall-clock seconds (default: 20)
#   REQUIRE_LIBFUZZER=1 Fail closed if no libFuzzer-capable Clang is found.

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

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
REQUIRE_LIBFUZZER="${REQUIRE_LIBFUZZER:-${REQUIRE_ALL_FORMAL:-0}}"
case "$REQUIRE_LIBFUZZER" in
  0|1) ;;
  *) echo "ERROR: REQUIRE_LIBFUZZER/REQUIRE_ALL_FORMAL must be 0 or 1, got '$REQUIRE_LIBFUZZER'." >&2; exit 2 ;;
esac
FUZZ_RUNS="${FUZZ_RUNS:-500}"
FUZZ_MAX_TIME="${FUZZ_MAX_TIME:-20}"
FUZZ_SEED="${FUZZ_SEED:-20261224}"

# Auto-detect a Clang with libFuzzer runtime (Homebrew LLVM on macOS, or Clang on Linux)
FUZZ_CC="${FUZZ_CC:-}"
if [[ -z "$FUZZ_CC" ]]; then
  for cand in \
    /opt/homebrew/opt/llvm/bin/clang \
    /usr/local/opt/llvm/bin/clang \
    "$(command -v clang-19 2>/dev/null || true)" \
    "$(command -v clang-18 2>/dev/null || true)" \
    "$(command -v clang-17 2>/dev/null || true)" \
    "$(command -v clang 2>/dev/null || true)"; do
    if [[ -n "$cand" && -x "$cand" ]]; then
      if "$cand" -x c -fsanitize=fuzzer -fsyntax-only /dev/null 2>/dev/null; then
        # Verify fuzzer runtime archive actually exists on macOS/Linux
        if "$cand" --print-file-name=libclang_rt.fuzzer_osx.a 2>/dev/null | grep -q "/" || \
           ls "$("$cand" --print-resource-dir 2>/dev/null)"/lib/*/*fuzzer* >/dev/null 2>&1; then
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

RUN_DIR="$ROOT/target/Debug/formal-runs/libfuzzer"
LABEL="wide"
EXTRA_FLAGS=()
if [[ "$COMPRESSED" -eq 1 ]]; then
  LABEL="compressed"
  EXTRA_FLAGS+=(-DSCALANATIVE_HELIX_COMPRESSED_REFS=1 -DSCALANATIVE_HELIX_COMPRESSED_SHIFT=3)
fi
CORPUS_DIR="$RUN_DIR/corpus_${LABEL}"
mkdir -p "$CORPUS_DIR"
export TMPDIR="$RUN_DIR"
BIN="$RUN_DIR/helix_state_fuzzer_${LABEL}"

SRCS=()
while IFS= read -r src; do
  SRCS+=("$src")
done < <(
  echo "$ROOT/nativelib/src/test/formal/helix/fuzz/helix_state_fuzzer.c"
  echo "$ROOT/nativelib/src/main/resources/scala-native/staticRoots.c"
  echo "$ROOT/nativelib/src/main/resources/scala-native/staticSections.c"
  find "$ROOT/nativelib/src/main/resources/scala-native/gc/helix" \
       "$ROOT/nativelib/src/main/resources/scala-native/gc/shared" \
       -name '*.c' | grep -v 'SafepointPollTrampoline' | sort
)

echo "=== [libFuzzer Gate ($LABEL)] Building with $FUZZ_CC ==="
SDK_FLAGS=()
if [[ "$(uname -s)" == "Darwin" ]] && command -v xcrun >/dev/null 2>&1; then
  SDK_FLAGS+=(-isysroot "$(xcrun --show-sdk-path)")
fi

"$FUZZ_CC" -std=gnu11 -O1 -g -fno-omit-frame-pointer \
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
  "${SRCS[@]}" -lpthread -lm -o "$BIN"

if [[ "$(uname -s)" == "Darwin" ]] && command -v codesign >/dev/null 2>&1; then
  codesign --force --sign - "$BIN" >/dev/null 2>&1
fi

echo "=== [libFuzzer Gate ($LABEL)] Running $FUZZ_RUNS coverage-guided iterations ==="
SYM_PATH="$(dirname "$FUZZ_CC")/llvm-symbolizer"
SYM_ENV=()
if [[ -x "$SYM_PATH" ]]; then
  SYM_ENV=(ASAN_SYMBOLIZER_PATH="$SYM_PATH")
fi
DETECT_LEAKS="${HELIX_FUZZ_DETECT_LEAKS:-1}"
FUZZ_LEAK_FLAGS=()
# On macOS, libdyld stores per-thread Mach-O TLV slabs in private kernel TSD
# invisible to mid-process LSan while Helix's persistent worker/coordinator
# daemon threads remain alive across fuzz inputs. Disable only libFuzzer's
# mid-process leak check on Darwin while keeping `ASAN_OPTIONS=detect_leaks=1`
# enabled so at-exit LSan verifies 0 leaks after `fuzzShutdownAtExit` joins all
# threads.
if [[ "$(uname -s)" == "Darwin" || "$DETECT_LEAKS" == "0" ]]; then
  FUZZ_LEAK_FLAGS+=(-detect_leaks=0)
  if [[ "$(uname -s)" == "Darwin" && "$DETECT_LEAKS" != "0" ]]; then
    echo "=== [libFuzzer Gate ($LABEL)] Darwin: skipping mid-process LSan (-detect_leaks=0); enforcing at-exit LSan (ASAN_OPTIONS=detect_leaks=${DETECT_LEAKS}) ==="
  fi
fi
env ${SYM_ENV[@]+"${SYM_ENV[@]}"} \
  GC_HELIX_VERIFY="${GC_HELIX_VERIFY:-1}" \
  GC_HELIX_CHECKMARK="${GC_HELIX_CHECKMARK:-1}" \
  ASAN_OPTIONS="detect_stack_use_after_return=0:detect_leaks=${DETECT_LEAKS}" \
  "$BIN" "$CORPUS_DIR" \
  -artifact_prefix="$RUN_DIR/" \
  ${FUZZ_LEAK_FLAGS[@]+"${FUZZ_LEAK_FLAGS[@]}"} \
  -len_control=0 \
  -rss_limit_mb=0 \
  -runs="$FUZZ_RUNS" -max_len=128 -max_total_time="$FUZZ_MAX_TIME" -seed="$FUZZ_SEED"
echo "LIBFUZZER_GATE_${LABEL}_PASS"

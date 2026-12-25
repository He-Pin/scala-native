#!/usr/bin/env bash
set -euo pipefail

MODE="default"
COMPRESSED=0
COMPRESSED_SHIFT=3
for arg in "$@"; do
  case "$arg" in
    --asan)              MODE="asan" ;;
    --lsan)              MODE="lsan" ;;
    --tsan)              MODE="tsan" ;;
    --ubsan)             MODE="ubsan" ;;
    --compressed)        COMPRESSED=1; COMPRESSED_SHIFT=3 ;;
    --compressed-shift4) COMPRESSED=1; COMPRESSED_SHIFT=4 ;;
    -h|--help)
      echo "Usage: $0 [--asan | --lsan | --tsan | --ubsan] [--compressed | --compressed-shift4]"
      exit 0
      ;;
    *)
      echo "Unknown option: $arg" >&2
      echo "Usage: $0 [--asan | --lsan | --tsan | --ubsan] [--compressed | --compressed-shift4]" >&2
      exit 2
      ;;
  esac
done

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
if [[ "$MODE" == "lsan" && -z "${CC:-}" && "$(uname -s)" == "Darwin" ]]; then
  for brew_cc in /opt/homebrew/opt/llvm/bin/clang /usr/local/opt/llvm/bin/clang; do
    if [[ -x "$brew_cc" ]]; then
      CC="$brew_cc"
      break
    fi
  done
fi
CC="${CC:-$(command -v clang-16 || command -v clang || command -v cc)}"
BUILD_TMP_BASE="${HELIX_TEST_TMPDIR:-$ROOT/target/Debug}"
mkdir -p "$BUILD_TMP_BASE"
TMPWORK="$(mktemp -d "$BUILD_TMP_BASE/helix_gc_test.XXXXXX")"
export TMPDIR="$TMPWORK"
OUT="$TMPWORK/helix_gc_test"
trap 'rm -rf "$TMPWORK"' EXIT

SAN_FLAGS=()
RUN_PREFIX=()
case "$MODE" in
  default) SAN_FLAGS=(-O2 -DGC_ASSERTIONS) ;;
  asan)
    SAN_FLAGS=(-O1 -g -fsanitize=address -fsanitize-address-use-after-return=never -fno-omit-frame-pointer -DGC_ASSERTIONS)
    if [[ "$(uname -s)" == "Linux" ]]; then
      export ASAN_OPTIONS="${ASAN_OPTIONS:-detect_stack_use_after_return=0:detect_leaks=1}"
      export HELIX_TEST_SHUTDOWN_AT_EXIT="${HELIX_TEST_SHUTDOWN_AT_EXIT:-1}"
    else
      export ASAN_OPTIONS="${ASAN_OPTIONS:-detect_stack_use_after_return=0:detect_leaks=0}"
    fi
    ;;
  lsan)
    SAN_FLAGS=(-O1 -g -fsanitize=address -fsanitize-address-use-after-return=never -fno-omit-frame-pointer -DGC_ASSERTIONS)
    export ASAN_OPTIONS="${ASAN_OPTIONS:-detect_stack_use_after_return=0:detect_leaks=1}"
    export HELIX_TEST_SHUTDOWN_AT_EXIT="${HELIX_TEST_SHUTDOWN_AT_EXIT:-1}"
    ;;
  tsan)
    SAN_FLAGS=(-O1 -g -fsanitize=thread -fno-omit-frame-pointer -DGC_ASSERTIONS)
    if command -v setarch >/dev/null 2>&1 && [[ "$(uname -m)" == "x86_64" ]]; then
      RUN_PREFIX=(setarch x86_64 -R)
    fi
    export TSAN_OPTIONS="${TSAN_OPTIONS:-die_after_fork=0}"
    ;;
  ubsan)   SAN_FLAGS=(-O1 -g -fsanitize=undefined,alignment -fno-sanitize-recover=all -fno-omit-frame-pointer -DGC_ASSERTIONS) ;;
esac

CFG_FLAGS=(
  -std=gnu11 -Wall -Wextra -Werror -Wno-unused-parameter -Wno-sign-compare
  -DSCALANATIVE_GC_HELIX -DSCALANATIVE_MULTITHREADING_ENABLED
  -DSCALANATIVE_GC_CONFIG_LOG_LEVEL=0
  -DSCALANATIVE_GC_CONFIG_TIME_RATIO=0.05
  -DSCALANATIVE_GC_CONFIG_MAX_FREE_RATIO=0.7
  -DSCALANATIVE_GC_CONFIG_FREE_RATIO=0.5
  -DSCALANATIVE_GC_CONFIG_SYNC_TIMEOUT_MS=5000
  -DSCALANATIVE_GC_CONFIG_SYNC_WARNING_INTERVAL_MS=1000
  -DSCALANATIVE_GC_CONFIG_STATS_ENABLED=1
  -DSCALANATIVE_GC_CONFIG_METRICS_ENABLED=1
  "-I$ROOT/nativelib/src/main/resources/scala-native"
  "-I$ROOT/nativelib/src/main/resources/scala-native/gc"
  "-I$ROOT/nativelib/src/main/resources/scala-native/gc/helix"
)
if "$CC" --version 2>/dev/null | grep -qi clang; then
  CFG_FLAGS+=(-Wthread-safety)
fi
if [[ "$COMPRESSED" -eq 1 ]]; then
  CFG_FLAGS+=(-DSCALANATIVE_HELIX_COMPRESSED_REFS=1 "-DSCALANATIVE_HELIX_COMPRESSED_SHIFT=${COMPRESSED_SHIFT}")
fi

SRCS=()
while IFS= read -r src; do
  SRCS+=("$src")
done < <(
  echo "$ROOT/nativelib/src/test/c/helix_gc_test.c"
  echo "$ROOT/nativelib/src/main/resources/scala-native/staticRoots.c"
  echo "$ROOT/nativelib/src/main/resources/scala-native/staticSections.c"
  find "$ROOT/nativelib/src/main/resources/scala-native/gc/helix" \
       "$ROOT/nativelib/src/main/resources/scala-native/gc/shared" \
       -name '*.c' | grep -v 'SafepointPollTrampoline' | sort
)

LABEL="$MODE"
if [[ "$COMPRESSED" -eq 1 ]]; then
  LABEL="${MODE}+compressed(shift=${COMPRESSED_SHIFT})"
fi
echo "Building helix_gc_test ($LABEL) with $CC..."
"$CC" "${SAN_FLAGS[@]}" "${CFG_FLAGS[@]}" "${SRCS[@]}" -lpthread -lm -o "$OUT"
if [[ "$(uname -s)" == "Darwin" ]] && command -v codesign >/dev/null 2>&1; then
  codesign --force --sign - "$OUT" >/dev/null 2>&1
fi
echo "Running helix_gc_test ($LABEL)..."
if [[ ${#RUN_PREFIX[@]} -gt 0 ]]; then
  "${RUN_PREFIX[@]}" "$OUT"
else
  "$OUT"
fi

#!/usr/bin/env bash
set -euo pipefail

MODE="default"
COMPRESSED=0
COMPRESSED_SHIFT=3
COMPACT_HEADER=0
COMPRESSED_ZERO_BASE=0
STACKFRAME=0
PRECISE_STACK=0
EXEC_MODE="auto"
USE_CACHE=1
NOCACHE=0
SCHED_SEED=""
HAS_SUITE=0
HAS_FILTER=0
HAS_PROFILE=0
TEST_ARGS=()

while [[ $# -gt 0 ]]; do
  case "$1" in
    --asan)              MODE="asan"; shift ;;
    --lsan)              MODE="lsan"; shift ;;
    --tsan)              MODE="tsan"; shift ;;
    --ubsan)             MODE="ubsan"; shift ;;
    --compressed)        COMPRESSED=1; COMPRESSED_SHIFT=3; shift ;;
    --compressed-shift4) COMPRESSED=1; COMPRESSED_SHIFT=4; shift ;;
    --compact-header)    COMPACT_HEADER=1; shift ;;
    --zero-based)        COMPRESSED_ZERO_BASE=1; shift ;;
    --stackframe)        STACKFRAME=1; shift ;;
    --precise-stack)     PRECISE_STACK=1; shift ;;
    --parallel)          EXEC_MODE="parallel"; shift ;;
    --sequential)        EXEC_MODE="sequential"; shift ;;
    --no-cache)          USE_CACHE=0; shift ;;
    --nocache)           NOCACHE=1; shift ;;
    --sched-seed)
      [[ $# -ge 2 && -n "$2" ]] || { echo "Missing value for --sched-seed" >&2; exit 2; }
      SCHED_SEED="$2"
      shift 2
      ;;
    --profile)
      HAS_PROFILE=1
      TEST_ARGS+=(--profile)
      shift
      ;;
    --suite)
      [[ $# -ge 2 ]] || { echo "Missing value for --suite" >&2; exit 2; }
      HAS_SUITE=1
      TEST_ARGS+=(--suite "$2")
      shift 2
      ;;
    --filter)
      [[ $# -ge 2 ]] || { echo "Missing value for --filter" >&2; exit 2; }
      HAS_FILTER=1
      TEST_ARGS+=(--filter "$2")
      shift 2
      ;;
    -h|--help)
      echo "Usage: $0 [--asan | --lsan | --tsan | --ubsan] [--compressed | --compressed-shift4] [--compact-header] [--stackframe] [--precise-stack] [--nocache] [--sched-seed <seed|auto>] [--parallel | --sequential] [--suite <name>] [--filter <substr>] [--profile] [--no-cache]"
      exit 0
      ;;
    *)
      echo "Unknown option: $1" >&2
      echo "Usage: $0 [--asan | --lsan | --tsan | --ubsan] [--compressed | --compressed-shift4] [--compact-header] [--stackframe] [--precise-stack] [--nocache] [--sched-seed <seed|auto>] [--parallel | --sequential] [--suite <name>] [--filter <substr>] [--profile] [--no-cache]" >&2
      exit 2
      ;;
  esac
done

REPEAT="${HELIX_TEST_REPEAT:-1}"
case "$REPEAT" in
  ''|*[!0-9]*) echo "ERROR: HELIX_TEST_REPEAT must be a positive integer, got '$REPEAT'" >&2; exit 2 ;;
esac
REPEAT=$((10#$REPEAT))
if [[ "$REPEAT" -lt 1 ]]; then
  echo "ERROR: HELIX_TEST_REPEAT must be >= 1, got '$REPEAT'" >&2
  exit 2
fi

if [[ "$EXEC_MODE" == "parallel" && ( "$HAS_SUITE" -eq 1 || "$HAS_FILTER" -eq 1 ) ]]; then
  echo "ERROR: --parallel cannot be combined with --suite or --filter." >&2
  exit 2
fi
if [[ "$HAS_SUITE" -eq 1 || "$HAS_FILTER" -eq 1 || "$HAS_PROFILE" -eq 1 ]]; then
  EXEC_MODE="sequential"
fi

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
source "$ROOT/scripts/helix-host-resources.sh"
HOST_OS="$(helix_detect_os)"
EXE_EXT=""
if [[ "$HOST_OS" == "windows" ]]; then
  EXE_EXT=".exe"
fi
if [[ "$MODE" == "lsan" && -z "${CC:-}" && "$HOST_OS" == "darwin" ]]; then
  for brew_cc in /opt/homebrew/opt/llvm/bin/clang /usr/local/opt/llvm/bin/clang; do
    if [[ -x "$brew_cc" ]]; then
      CC="$brew_cc"
      break
    fi
  done
fi
if [[ -z "${CC:-}" ]]; then
  CC="$(helix_detect_clang 2>/dev/null || command -v cc || command -v gcc || true)"
fi
if [[ -z "$CC" ]]; then
  echo "ERROR: No C compiler found (install clang/gcc or set CC)." >&2
  exit 1
fi
BUILD_TMP_BASE="${HELIX_TEST_TMPDIR:-$ROOT/target/Debug}"
mkdir -p "$BUILD_TMP_BASE"
TMPWORK="$(mktemp -d "$BUILD_TMP_BASE/helix_gc_test.XXXXXX")"
export TMPDIR="$TMPWORK"
OUT="$TMPWORK/helix_gc_test${EXE_EXT}"
OBJDIR=""
PIDS=()
SPIDS=()
cleanup_test_helix() {
  if [[ "${#PIDS[@]}" -gt 0 ]]; then
    kill "${PIDS[@]}" 2>/dev/null || true
  fi
  if [[ "${#SPIDS[@]}" -gt 0 ]]; then
    kill "${SPIDS[@]}" 2>/dev/null || true
  fi
  if [[ -n "$OBJDIR" && -d "$OBJDIR" ]]; then
    rm -f "$OBJDIR"/*.tmp.$$.* "$OBJDIR/helix_gc_test${EXE_EXT}.tmp.$$" "$OBJDIR/.link_manifest.tmp.$$"
  fi
  rm -rf "$TMPWORK"
}
trap cleanup_test_helix EXIT
trap 'cleanup_test_helix; exit 130' INT
trap 'cleanup_test_helix; exit 143' TERM

if [[ "$NOCACHE" -eq 1 ]]; then
  export GC_HELIX_NOCACHE=1
fi
if [[ -n "$SCHED_SEED" ]]; then
  export GC_HELIX_SCHED_SEED="$SCHED_SEED"
fi
SCHED_SEED_LC="$(printf '%s' "${GC_HELIX_SCHED_SEED:-}" | tr '[:upper:]' '[:lower:]')"
case "$SCHED_SEED_LC" in
  auto|random)
    RESOLVED_SEED=""
    if [[ -r /dev/urandom ]] && command -v od >/dev/null 2>&1; then
      RAW_HEX="$(od -An -tx1 -N8 /dev/urandom 2>/dev/null | tr -d ' \n\t\r' || true)"
      if [[ "$RAW_HEX" =~ ^[0-9a-fA-F]{16}$ && "$RAW_HEX" != "0000000000000000" ]]; then
        RESOLVED_SEED="0x${RAW_HEX}"
      fi
    fi
    if [[ -z "$RESOLVED_SEED" ]]; then
      RESOLVED_SEED="$(printf '0x%08x%08x' "$(date +%s)" "$$")"
    fi
    export GC_HELIX_SCHED_SEED="$RESOLVED_SEED"
    SCHED_SEED_LC="$(printf '%s' "$RESOLVED_SEED" | tr '[:upper:]' '[:lower:]')"
    ;;
esac

SAN_FLAGS=()
LINK_FLAGS=()
RUN_PREFIX=()
case "$MODE" in
  default) SAN_FLAGS=(-O2 -DGC_ASSERTIONS) ;;
  asan)
    SAN_FLAGS=(-O1 -g -fsanitize=address -fsanitize-address-use-after-return=never -fno-omit-frame-pointer -DGC_ASSERTIONS)
    LINK_FLAGS=(-g -fsanitize=address)
    _asan_opts="$(helix_merge_san_opt "${ASAN_OPTIONS:-}" "detect_stack_use_after_return" "0")"
    if [[ "$HOST_OS" == "linux" ]]; then
      _asan_opts="$(helix_merge_san_opt "$_asan_opts" "detect_leaks" "1")"
      export HELIX_TEST_SHUTDOWN_AT_EXIT="${HELIX_TEST_SHUTDOWN_AT_EXIT:-1}"
    else
      _asan_opts="$(helix_merge_san_opt "$_asan_opts" "detect_leaks" "0")"
    fi
    export ASAN_OPTIONS="$_asan_opts"
    ;;
  lsan)
    if [[ "$HOST_OS" == "windows" ]]; then
      echo "ERROR: LeakSanitizer (--lsan) is not supported on Windows." >&2
      exit 2
    fi
    SAN_FLAGS=(-O1 -g -fsanitize=address -fsanitize-address-use-after-return=never -fno-omit-frame-pointer -DGC_ASSERTIONS)
    LINK_FLAGS=(-g -fsanitize=address)
    _asan_opts="$(helix_merge_san_opt "${ASAN_OPTIONS:-}" "detect_stack_use_after_return" "0")"
    _asan_opts="$(helix_merge_san_opt "$_asan_opts" "detect_leaks" "1")"
    export ASAN_OPTIONS="$_asan_opts"
    export HELIX_TEST_SHUTDOWN_AT_EXIT="${HELIX_TEST_SHUTDOWN_AT_EXIT:-1}"
    ;;
  tsan)
    if [[ "$HOST_OS" == "windows" ]]; then
      echo "ERROR: ThreadSanitizer (--tsan) is not supported on Windows." >&2
      exit 2
    fi
    SAN_FLAGS=(-O1 -g -fsanitize=thread -fno-omit-frame-pointer -DGC_ASSERTIONS)
    LINK_FLAGS=(-g -fsanitize=thread)
    if [[ "$HOST_OS" == "linux" ]] && command -v setarch >/dev/null 2>&1 && [[ "$(uname -m)" == "x86_64" ]]; then
      RUN_PREFIX=(setarch x86_64 -R)
    fi
    export TSAN_OPTIONS="$(helix_merge_san_opt "${TSAN_OPTIONS:-}" "die_after_fork" "0")"
    ;;
  ubsan)
    SAN_FLAGS=(-O1 -g -fsanitize=undefined,alignment -fno-sanitize-recover=all -fno-omit-frame-pointer -DGC_ASSERTIONS)
    LINK_FLAGS=(-g -fsanitize=undefined,alignment)
    ;;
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
  "-I$ROOT/nativelib/src/test/c/helix"
)
if "$CC" --version 2>/dev/null | grep -qi clang; then
  # The build passes this to every non-sanitized clang build of the runtime.
  # Leave it out and the slow paths are compiled another way than in a program.
  CFG_FLAGS+=(-Wthread-safety)
  if [[ "$MODE" == "default" ]]; then
    CFG_FLAGS+=(-DSCALANATIVE_HELIX_PRESERVE_MOST=1)
  fi
fi
if [[ "$COMPRESSED" -eq 1 ]]; then
  CFG_FLAGS+=(-DSCALANATIVE_HELIX_COMPRESSED_REFS=1 "-DSCALANATIVE_HELIX_COMPRESSED_SHIFT=${COMPRESSED_SHIFT}")
fi
# One word that holds the class and the lock, as in builds for 64-bit targets.
if [[ "$COMPACT_HEADER" -eq 1 ]]; then
  CFG_FLAGS+=(-DSCALANATIVE_COMPACT_OBJECT_HEADER -DSCALANATIVE_COMPACT_CLASS_REF_SHIFT=32)
fi
if [[ "$COMPRESSED_ZERO_BASE" -eq 1 ]]; then
  # The heap is at a low address, where sanitizers keep their shadow memory,
  # and above the sections of a position dependent executable.
  if [[ "$COMPRESSED" -eq 0 || "$(uname -s)" != "Linux" ]] ||
     [[ "$MODE" != "default" && "$MODE" != "ubsan" ]]; then
    echo "ERROR: --zero-based needs --compressed or --compressed-shift4, Linux, and no address space sanitizer" >&2
    exit 2
  fi
  CFG_FLAGS+=(-DSCALANATIVE_HELIX_COMPRESSED_ZERO_BASE=1)
  LINK_FLAGS+=(-no-pie)
fi
if [[ "$STACKFRAME" -eq 1 ]]; then
  CFG_FLAGS+=(
    -DSCALANATIVE_HELIX_STATEPOINT
    -DSCALANATIVE_HELIX_STACKFRAME
    "-I$ROOT/nativelib/src/main/resources/scala-native/gc/shared/stackslice"
  )
elif [[ "$PRECISE_STACK" -eq 1 ]]; then
  CFG_FLAGS+=(
    -DSCALANATIVE_HELIX_STATEPOINT
    "-I$ROOT/nativelib/src/main/resources/scala-native/gc/shared/stackslice"
  )
fi

SRCS=()
while IFS= read -r src; do
  SRCS+=("$src")
done < <(
  find "$ROOT/nativelib/src/test/c/helix" -maxdepth 1 -name '*.c' | sort
  echo "$ROOT/nativelib/src/main/resources/scala-native/staticRoots.c"
  echo "$ROOT/nativelib/src/main/resources/scala-native/staticSections.c"
  echo "$ROOT/nativelib/src/main/resources/scala-native/externalThreadStack.c"
  echo "$ROOT/nativelib/src/main/resources/scala-native/nativeMemory.c"
  echo "$ROOT/nativelib/src/main/resources/scala-native/StackTrace.c"
  find "$ROOT/nativelib/src/main/resources/scala-native/gc/helix" \
       "$ROOT/nativelib/src/main/resources/scala-native/gc/shared" \
       -name '*.c' | grep -v 'SafepointPollTrampoline' | sort
)

NCPU="$(helix_detect_effective_cpus)"
MEM_GIB="$(helix_detect_effective_mem_gib)"
if [[ "${HELIX_TEST_JOBS+x}" == "x" ]]; then
  JOBS="$HELIX_TEST_JOBS"
  case "$JOBS" in
    ''|*[!0-9]*|??????????*) echo "ERROR: HELIX_TEST_JOBS must be an integer in 1..256, got '$JOBS'" >&2; exit 2 ;;
  esac
  JOBS=$((10#$JOBS))
  if [[ "$JOBS" -lt 1 || "$JOBS" -gt 256 ]]; then
    echo "ERROR: HELIX_TEST_JOBS must be in 1..256, got '$JOBS'" >&2
    exit 2
  fi
else
  JOBS="$(helix_calc_ram_jobs "$NCPU" "$MEM_GIB" 2 32)"
fi

# Persistent incremental object cache keyed by compiler + flags (with `-MMD`
# header dependency checks so header edits always recompile affected TUs).
if [[ "$ROOT" == *" "* ]]; then
  USE_CACHE=0
fi
if [[ "$USE_CACHE" -eq 1 ]]; then
  CC_VER="$("$CC" --version 2>/dev/null | head -n 1 || echo "$CC")"
  KEY_RAW="${CC}|${CC_VER}|$(uname -s)-$(uname -m)|${SAN_FLAGS[*]}|${CFG_FLAGS[*]}"
  if command -v shasum >/dev/null 2>&1; then
    CFG_HASH="$(printf '%s' "$KEY_RAW" | shasum -a 256 | awk '{print substr($1,1,16)}')"
  elif command -v sha256sum >/dev/null 2>&1; then
    CFG_HASH="$(printf '%s' "$KEY_RAW" | sha256sum | awk '{print substr($1,1,16)}')"
  else
    CFG_HASH="$(printf '%s' "$KEY_RAW" | cksum | awk '{print $1}')"
  fi
  OBJDIR="$BUILD_TMP_BASE/helix_c_cache/${MODE}_c${COMPRESSED}s${COMPRESSED_SHIFT}z${COMPRESSED_ZERO_BASE}f${STACKFRAME}p${PRECISE_STACK}_${CFG_HASH}"
else
  OBJDIR="$TMPWORK/obj"
fi
mkdir -p "$OBJDIR"

obj_is_fresh() {
  local obj="$1"
  local dep="$2"
  local src="$3"
  [[ -f "$obj" && -f "$dep" && "$obj" -nt "$src" ]] || return 1
  local deps
  deps="$(sed -e 's/\\$//' -e '1s/^[^:]*://' "$dep")"
  local d
  for d in $deps; do
    if [[ ! -e "$d" || "$d" -nt "$obj" ]]; then
      return 1
    fi
  done
  return 0
}

LABEL="$MODE"
if [[ "$COMPRESSED" -eq 1 ]]; then
  LABEL="${LABEL}+compressed(shift=${COMPRESSED_SHIFT})"
fi
if [[ "$COMPRESSED_ZERO_BASE" -eq 1 ]]; then
  LABEL="${LABEL}+zero-based"
fi
if [[ "$STACKFRAME" -eq 1 ]]; then
  LABEL="${LABEL}+stackframe"
elif [[ "$PRECISE_STACK" -eq 1 ]]; then
  LABEL="${LABEL}+precise-stack"
fi
if [[ "$COMPACT_HEADER" -eq 1 ]]; then
  LABEL="${LABEL}+compact-header"
fi
if [[ "$NOCACHE" -eq 1 || "${GC_HELIX_NOCACHE:-0}" == "1" ]]; then
  LABEL="${LABEL}+nocache"
fi
case "$SCHED_SEED_LC" in
  ""|0|0x0|0x0000000000000000|off|false|none) ;;
  *) LABEL="${LABEL}+sched(${GC_HELIX_SCHED_SEED})" ;;
esac

OBJS=()
TO_COMPILE_SRCS=()
TO_COMPILE_OBJS=()
TO_COMPILE_DEPS=()
PYTHON_BIN="$(helix_detect_python 2>/dev/null || true)"
if [[ "$USE_CACHE" -eq 1 && -n "$PYTHON_BIN" ]]; then
  STALE_LIST="$("$PYTHON_BIN" -I - "$ROOT" "$OBJDIR" "${SRCS[@]}" <<'PY'
import os, sys
root, objdir = sys.argv[1], sys.argv[2]
srcs = sys.argv[3:]
for src in srcs:
    rel = src[len(root) + 1:] if src.startswith(root + "/") else src
    key = rel.replace("/", "__")
    if key.endswith(".c"):
        key = key[:-2]
    obj = os.path.join(objdir, key + ".o")
    dep = os.path.join(objdir, key + ".d")
    fresh = False
    try:
        obj_mt = os.path.getmtime(obj)
        if obj_mt > os.path.getmtime(src) and os.path.isfile(dep):
            with open(dep, "r") as f:
                txt = f.read().replace("\\\n", " ")
            parts = txt.split(":", 1)
            if len(parts) == 2:
                deps = parts[1].split()
                fresh = all(os.path.exists(d) and os.path.getmtime(d) < obj_mt for d in deps)
    except OSError:
        fresh = False
    print(("0" if fresh else "1") + "\t" + src + "\t" + obj + "\t" + dep)
PY
)"
  while IFS=$'\t' read -r stale src obj dep; do
    OBJS+=("$obj")
    if [[ "$stale" == "1" ]]; then
      TO_COMPILE_SRCS+=("$src")
      TO_COMPILE_OBJS+=("$obj")
      TO_COMPILE_DEPS+=("$dep")
    fi
  done <<< "$STALE_LIST"
else
  for src in "${SRCS[@]}"; do
    rel="${src#$ROOT/}"
    safe_key="${rel//\//__}"
    obj="$OBJDIR/${safe_key%.c}.o"
    dep="$OBJDIR/${safe_key%.c}.d"
    OBJS+=("$obj")
    if [[ "$USE_CACHE" -eq 0 ]] || ! obj_is_fresh "$obj" "$dep" "$src"; then
      TO_COMPILE_SRCS+=("$src")
      TO_COMPILE_OBJS+=("$obj")
      TO_COMPILE_DEPS+=("$dep")
    fi
  done
fi

REBUILD_COUNT="${#TO_COMPILE_SRCS[@]}"
CACHED_BIN="$OBJDIR/helix_gc_test${EXE_EXT}"
MANIFEST_FILE="$OBJDIR/.link_manifest"
CUR_MANIFEST="$(printf '%s\n' "${SRCS[@]}")"
NEED_LINK=1
if [[ "$USE_CACHE" -eq 1 && "$REBUILD_COUNT" -eq 0 && -x "$CACHED_BIN" && -f "$MANIFEST_FILE" ]]; then
  if [[ "$(cat "$MANIFEST_FILE")" == "$CUR_MANIFEST" ]]; then
    NEED_LINK=0
    for obj in "${OBJS[@]}"; do
      if [[ "$obj" -nt "$CACHED_BIN" ]]; then
        NEED_LINK=1
        break
      fi
    done
  fi
fi
echo "Building helix_gc_test ($LABEL, os=$HOST_OS, ${REBUILD_COUNT}/${#SRCS[@]} TUs to compile, link=${NEED_LINK}, jobs=$JOBS) with $CC..."
if [[ "$REBUILD_COUNT" -gt 0 ]]; then
  PIDS=()
  FAIL=0
  for ((i = 0; i < REBUILD_COUNT; i++)); do
    src="${TO_COMPILE_SRCS[$i]}"
    obj="${TO_COMPILE_OBJS[$i]}"
    dep="${TO_COMPILE_DEPS[$i]}"
    tmp_obj="${obj}.tmp.$$.${i}"
    tmp_dep="${dep}.tmp.$$.${i}"
    (
      "$CC" "${SAN_FLAGS[@]}" "${CFG_FLAGS[@]}" -MMD -MF "$tmp_dep" -MT "$obj" \
        -c "$src" -o "$tmp_obj" && mv -f "$tmp_dep" "$dep" && mv -f "$tmp_obj" "$obj"
    ) &
    PIDS+=("$!")
    if [[ "${#PIDS[@]}" -ge "$JOBS" ]]; then
      for pid in "${PIDS[@]}"; do
        if ! wait "$pid"; then FAIL=1; fi
      done
      PIDS=()
    fi
  done
  if [[ "${#PIDS[@]}" -gt 0 ]]; then
    for pid in "${PIDS[@]}"; do
      if ! wait "$pid"; then FAIL=1; fi
    done
    PIDS=()
  fi
  if [[ "$FAIL" -ne 0 ]]; then
    rm -f "$OBJDIR"/*.tmp.$$.*
    echo "Compilation failed for helix_gc_test ($LABEL)" >&2
    exit 1
  fi
fi

EXTRA_LIBS=(-lpthread -lm)
if [[ "$HOST_OS" == "linux" ]]; then
  EXTRA_LIBS+=(-ldl)
elif [[ "$HOST_OS" == "windows" ]]; then
  EXTRA_LIBS+=(-lws2_32 -ldbghelp -lpsapi -lbcrypt)
fi

if [[ "$NEED_LINK" -eq 1 ]]; then
  LINK_LOG="$TMPWORK/link.log"
  if [[ "$USE_CACHE" -eq 1 ]]; then
    tmp_bin="${CACHED_BIN}.tmp.$$"
    if ! "$CC" ${LINK_FLAGS[@]+"${LINK_FLAGS[@]}"} "${OBJS[@]}" "${EXTRA_LIBS[@]}" -o "$tmp_bin" >"$LINK_LOG" 2>&1; then
      cat "$LINK_LOG" >&2
      exit 1
    fi
    helix_check_linker_warnings "$LINK_LOG" "helix_gc_test ($LABEL)"
    if [[ "$HOST_OS" == "darwin" ]] && command -v codesign >/dev/null 2>&1; then
      codesign --force --sign - "$tmp_bin" >/dev/null 2>&1
    fi
    mv -f "$tmp_bin" "$CACHED_BIN"
    printf '%s\n' "${SRCS[@]}" > "${MANIFEST_FILE}.tmp.$$"
    mv -f "${MANIFEST_FILE}.tmp.$$" "$MANIFEST_FILE"
    OUT="$CACHED_BIN"
  else
    if ! "$CC" ${LINK_FLAGS[@]+"${LINK_FLAGS[@]}"} "${OBJS[@]}" "${EXTRA_LIBS[@]}" -o "$OUT" >"$LINK_LOG" 2>&1; then
      cat "$LINK_LOG" >&2
      exit 1
    fi
    helix_check_linker_warnings "$LINK_LOG" "helix_gc_test ($LABEL)"
    if [[ "$HOST_OS" == "darwin" ]] && command -v codesign >/dev/null 2>&1; then
      codesign --force --sign - "$OUT" >/dev/null 2>&1
    fi
  fi
else
  OUT="$CACHED_BIN"
fi

if [[ "$EXEC_MODE" == "auto" ]]; then
  MIN_PAR_MEM=8
  if [[ "$MODE" == "asan" || "$MODE" == "lsan" || "$MODE" == "tsan" ]]; then
    MIN_PAR_MEM=12
  fi
  if [[ "$REPEAT" -eq 1 && "$NCPU" -ge 8 && "$MEM_GIB" -ge "$MIN_PAR_MEM" ]]; then
    EXEC_MODE="parallel"
  else
    EXEC_MODE="sequential"
  fi
fi

run_single() {
  if [[ ${#RUN_PREFIX[@]} -gt 0 ]]; then
    "${RUN_PREFIX[@]}" "$OUT" ${TEST_ARGS[@]+"${TEST_ARGS[@]}"} "$@"
  else
    "$OUT" ${TEST_ARGS[@]+"${TEST_ARGS[@]}"} "$@"
  fi
}

echo "Running helix_gc_test ($LABEL, mode=$EXEC_MODE, repeat=$REPEAT)..."
for ((run_i = 1; run_i <= REPEAT; run_i++)); do
  if [[ "$REPEAT" -gt 1 ]]; then
    echo "--- Run ${run_i}/${REPEAT} ($LABEL) ---"
  fi
  if [[ "$EXEC_MODE" == "parallel" ]]; then
    SUITES=()
    while IFS= read -r suite_name; do
      [[ -n "$suite_name" ]] && SUITES+=("$suite_name")
    done < <(run_single --list-suites)
    if [[ "${#SUITES[@]}" -eq 0 ]]; then
      echo "ERROR: '$OUT --list-suites' returned 0 suites." >&2
      exit 1
    fi
    # Each suite runs with GC_NPROCS=4; cap concurrent suites by both NCPU/4
    # and effective RAM (strict floor = 1) so parallel fanout assertions never
    # starve for cores and small-RAM CI containers never OOM under ASan/TSan.
    SUITE_BY_CPU=$(( NCPU / 4 ))
    [[ "$SUITE_BY_CPU" -lt 1 ]] && SUITE_BY_CPU=1
    SUITE_GIB=4
    if [[ "$MODE" == "asan" || "$MODE" == "lsan" || "$MODE" == "tsan" ]]; then
      SUITE_GIB=6
    fi
    SUITE_PAR="$(helix_calc_ram_jobs "$SUITE_BY_CPU" "$MEM_GIB" "$SUITE_GIB" "${#SUITES[@]}")"
    SPIDS=()
    SLOGS=()
    SNAMES=()
    SFAIL=0
    for s in "${SUITES[@]}"; do
      slog="$TMPWORK/suite_${s}.log"
      SLOGS+=("$slog")
      SNAMES+=("$s")
      while [[ "$(jobs -pr | wc -l | tr -d ' ')" -ge "$SUITE_PAR" ]]; do
        sleep 0.05
      done
      ( run_single --suite "$s" ) >"$slog" 2>&1 &
      SPIDS+=("$!")
    done
    for ((si = 0; si < ${#SPIDS[@]}; si++)); do
      set +e
      wait "${SPIDS[$si]}"
      rc=$?
      set -e
      if [[ "$rc" -ne 0 ]]; then
        echo "=== FAILED SUITE: ${SNAMES[$si]} (rc=$rc) ===" >&2
        cat "${SLOGS[$si]}" >&2
        SFAIL=1
      else
        cat "${SLOGS[$si]}"
      fi
    done
    SPIDS=()
    if [[ "$SFAIL" -ne 0 ]]; then
      exit 1
    fi
    echo "=== ALL HELIX GC C TEST SUITES PASSED (${#SUITES[@]}/${#SUITES[@]} parallel) ==="
  else
    run_single
  fi
done

if [[ "$STACKFRAME" -eq 1 ]]; then
  SF_OUT="$TMPWORK/helix_stack_frame_test"
  SF_SRCS=(
    "$ROOT/nativelib/src/test/c/helix_stack_frame_test.c"
    "$ROOT/nativelib/src/main/resources/scala-native/gc/helix/HelixStackFrame.c"
    "$ROOT/nativelib/src/main/resources/scala-native/gc/shared/stackslice/ReferenceMap.c"
    "$ROOT/nativelib/src/main/resources/scala-native/gc/shared/stackslice/StackFrameSlice.c"
    "$ROOT/nativelib/src/main/resources/scala-native/gc/shared/stackslice/StackMapAdapter.c"
    "$ROOT/nativelib/src/main/resources/scala-native/gc/shared/stackslice/CfiCsrExtractor.c"
    "$ROOT/nativelib/src/main/resources/scala-native/gc/shared/stackslice/StackSliceDelimccOneshot.c"
    "$ROOT/nativelib/src/main/resources/scala-native/gc/shared/stackslice/StackSliceDelimccMultishot.c"
  )
  echo "Building helix_stack_frame_test ($LABEL) with $CC..."
  "$CC" "${SAN_FLAGS[@]}" \
    -std=gnu11 -Wall -Wextra -Wno-unused-parameter -Wno-sign-compare \
    -DSCALANATIVE_GC_HELIX -DHELIX_FOOTPRINT_DISABLED=1 -DSCALANATIVE_HELIX_STATEPOINT -DSCALANATIVE_HELIX_STACKFRAME \
    "-I$ROOT/nativelib/src/main/resources/scala-native" \
    "-I$ROOT/nativelib/src/main/resources/scala-native/gc" \
    "-I$ROOT/nativelib/src/main/resources/scala-native/gc/helix" \
    "-I$ROOT/nativelib/src/main/resources/scala-native/gc/shared/stackslice" \
    "${SF_SRCS[@]}" -lpthread -o "$SF_OUT"
  if [[ "$(uname -s)" == "Darwin" ]] && command -v codesign >/dev/null 2>&1; then
    codesign --force --sign - "$SF_OUT" >/dev/null 2>&1
  fi
  echo "Running helix_stack_frame_test ($LABEL)..."
  if [[ ${#RUN_PREFIX[@]} -gt 0 ]]; then
    "${RUN_PREFIX[@]}" "$SF_OUT"
  else
    "$SF_OUT"
  fi
fi

if [[ "$PRECISE_STACK" -eq 1 ]]; then
  REGS_OUT="$TMPWORK/delimcc_parked_registers_test"
  echo "Building delimcc_parked_registers_test ($LABEL) with $CC..."
  "$CC" "${SAN_FLAGS[@]}" \
    -std=gnu11 -Wall -Wextra -Wno-unused-parameter -Wno-sign-compare \
    -DSCALANATIVE_GC_HELIX -DSCALANATIVE_HELIX_STATEPOINT \
    -D__SCALANATIVE_DELIMCC_ONESHOT -DSCALANATIVE_MULTITHREADING_ENABLED \
    "-I$ROOT/nativelib/src/main/resources/scala-native" \
    "-I$ROOT/nativelib/src/main/resources/scala-native/gc" \
    "$ROOT/nativelib/src/test/c/delimcc_parked_registers_test.c" \
    "$ROOT/nativelib/src/main/resources/scala-native/delimcc/switch.S" \
    -lpthread -o "$REGS_OUT"
  if [[ "$(uname -s)" == "Darwin" ]] && command -v codesign >/dev/null 2>&1; then
    codesign --force --sign - "$REGS_OUT" >/dev/null 2>&1
  fi
  echo "Running delimcc_parked_registers_test ($LABEL)..."
  if [[ ${#RUN_PREFIX[@]} -gt 0 ]]; then
    "${RUN_PREFIX[@]}" "$REGS_OUT"
  else
    "$REGS_OUT"
  fi
fi

if [[ "$PRECISE_STACK" -eq 1 ]]; then
  SHARED_STACKSLICE_SRCS=(
    "$ROOT/nativelib/src/main/resources/scala-native/gc/shared/stackslice/ReferenceMap.c"
    "$ROOT/nativelib/src/main/resources/scala-native/gc/shared/stackslice/StackFrameSlice.c"
    "$ROOT/nativelib/src/main/resources/scala-native/gc/shared/stackslice/StackMapAdapter.c"
    "$ROOT/nativelib/src/main/resources/scala-native/gc/shared/stackslice/CfiCsrExtractor.c"
    "$ROOT/nativelib/src/main/resources/scala-native/gc/shared/stackslice/StackSliceDelimccOneshot.c"
    "$ROOT/nativelib/src/main/resources/scala-native/gc/shared/stackslice/StackSliceDelimccMultishot.c"
  )

  for GC_PAIR in \
    "commix:SCALANATIVE_GC_COMMIX:CommixPreciseStack.c:commix_precise_stack_test.c" \
    "immix:SCALANATIVE_GC_IMMIX:ImmixPreciseStack.c:immix_precise_stack_test.c"; do
    IFS=':' read -r GC_DIR GC_MACRO GC_BRIDGE_C GC_TEST_C <<< "$GC_PAIR"
    PS_OUT="$TMPWORK/${GC_DIR}_precise_stack_test"
    echo "Building ${GC_DIR}_precise_stack_test ($MODE+precise-stack) with $CC..."
    "$CC" "${SAN_FLAGS[@]}" \
      -std=gnu11 -Wall -Wextra -Wno-unused-parameter -Wno-sign-compare \
      "-D${GC_MACRO}" -DSCALANATIVE_PRECISE_STACK \
      "-I$ROOT/nativelib/src/main/resources/scala-native" \
      "-I$ROOT/nativelib/src/main/resources/scala-native/gc" \
      "-I$ROOT/nativelib/src/main/resources/scala-native/gc/${GC_DIR}" \
      "-I$ROOT/nativelib/src/main/resources/scala-native/gc/shared/stackslice" \
      "$ROOT/nativelib/src/test/c/${GC_TEST_C}" \
      "$ROOT/nativelib/src/main/resources/scala-native/gc/${GC_DIR}/${GC_BRIDGE_C}" \
      "${SHARED_STACKSLICE_SRCS[@]}" -lpthread -o "$PS_OUT"
    if [[ "$(uname -s)" == "Darwin" ]] && command -v codesign >/dev/null 2>&1; then
      codesign --force --sign - "$PS_OUT" >/dev/null 2>&1
    fi
    echo "Running ${GC_DIR}_precise_stack_test ($MODE+precise-stack)..."
    if [[ ${#RUN_PREFIX[@]} -gt 0 ]]; then
      "${RUN_PREFIX[@]}" "$PS_OUT"
    else
      "$PS_OUT"
    fi
  done
fi

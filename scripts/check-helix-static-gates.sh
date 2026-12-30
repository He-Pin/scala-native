#!/usr/bin/env bash
set -euo pipefail

# =============================================================================
# Helix GC Unified Fast Static, Embedded & Static-Analyzer Gate
# =============================================================================
# Runs in one fast command (suitable for local pre-commit & Linux/macOS CI):
#   1. Clang -Wthread-safety + OS availability gate (`check-helix-thread-safety.sh`)
#   2. Microarchitecture Roofline & host `offsetof` cache-line isolation (`check-helix-roofline.py`)
#   3. Hot-path SIMD / SWAR instruction budget & 256-mask parity (`check-helix-mca.sh`)
#   4. Host single-threaded `SCALANATIVE_GC_HELIX_NO_MMU=1` build + 0-mmap/0-pthread symbol purity
#   5. Bare-metal Playdate Cortex-M7 freestanding check (plus Apple WatchOS 32-bit ILP32 on macOS)
#   6. Clang Static Analyzer (`clang --analyze`) across all `gc/helix/*.c` TUs (0 warnings)
#   6b/6c/6d. In-flight exception root check (0 linker warnings), STW/TTSP gate self-test,
#             and `GC_HELIX_*` env registry / compat expiry / benchmark hygiene gate (`check-helix-hygiene.py`)
#   7. LLVM IR Transitive Call-Graph Gate (`check-helix-calls.py`)

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
source "$ROOT/scripts/helix-host-resources.sh"
HOST_OS="$(helix_detect_os)"
CC="${CC:-$(helix_detect_clang 2>/dev/null || true)}"
if [[ -z "$CC" ]] || ! "$CC" --version 2>/dev/null | grep -qi clang; then
  echo "ERROR: Clang is required for check-helix-static-gates.sh." >&2
  exit 1
fi

NCPU="$(helix_detect_effective_cpus)"
MEM_GIB="$(helix_detect_effective_mem_gib)"
if [[ "${HELIX_STATIC_JOBS+x}" == "x" ]]; then
  JOBS="$HELIX_STATIC_JOBS"
  case "$JOBS" in
    ''|*[!0-9]*|??????????*) echo "ERROR: HELIX_STATIC_JOBS must be an integer in 1..256, got '$JOBS'" >&2; exit 2 ;;
  esac
  JOBS=$((10#$JOBS))
  if [[ "$JOBS" -lt 1 || "$JOBS" -gt 256 ]]; then
    echo "ERROR: HELIX_STATIC_JOBS must be in 1..256, got '$JOBS'" >&2
    exit 2
  fi
else
  JOBS="$(helix_calc_ram_jobs "$NCPU" "$MEM_GIB" 2 32)"
fi

BUILD_TMP_BASE="${HELIX_TEST_TMPDIR:-$ROOT/target/Debug}"
mkdir -p "$BUILD_TMP_BASE"
TMPWORK="$(mktemp -d "$BUILD_TMP_BASE/helix_static_gates.XXXXXX")"
export TMPDIR="$TMPWORK"
PIDS=()
CLEANED=0
cleanup_static_gates() {
  if [[ "$CLEANED" -ne 0 ]]; then
    return
  fi
  CLEANED=1
  if [[ "${#PIDS[@]}" -gt 0 ]]; then
    kill "${PIDS[@]}" 2>/dev/null || true
    PIDS=()
  fi
  rm -rf "$TMPWORK"
}
trap cleanup_static_gates EXIT
trap 'cleanup_static_gates; exit 130' INT
trap 'cleanup_static_gates; exit 143' TERM

HELIX_DIR="$ROOT/nativelib/src/main/resources/scala-native/gc/helix"
INC_FLAGS=(
  "-I$ROOT/nativelib/src/main/resources/scala-native"
  "-I$ROOT/nativelib/src/main/resources/scala-native/gc"
  "-I$HELIX_DIR"
)
GC_COMMON_DEFS=(
  -DSCALANATIVE_GC_HELIX
  -DSCALANATIVE_GC_CONFIG_LOG_LEVEL=0
  -DSCALANATIVE_GC_CONFIG_TIME_RATIO=0.05
  -DSCALANATIVE_GC_CONFIG_MAX_FREE_RATIO=0.7
  -DSCALANATIVE_GC_CONFIG_FREE_RATIO=0.5
  -DSCALANATIVE_GC_CONFIG_SYNC_TIMEOUT_MS=5000
  -DSCALANATIVE_GC_CONFIG_SYNC_WARNING_INTERVAL_MS=1000
  -DSCALANATIVE_GC_CONFIG_STATS_ENABLED=0
  -DSCALANATIVE_GC_CONFIG_METRICS_ENABLED=1
)

echo "=== [Static Gate 1/7] Clang -Wthread-safety & Availability (mem=${MEM_GIB}GiB, jobs=$JOBS) ==="
HELIX_TSA_JOBS="${HELIX_TSA_JOBS-$JOBS}" CC="$CC" "$ROOT/scripts/check-helix-thread-safety.sh"

echo ""
echo "=== [Static Gate 2/7] Roofline & Host Cache-Line Isolation ==="
PYTHON="$(helix_detect_python 2>/dev/null || true)"
if [[ -z "$PYTHON" ]]; then
  echo "ERROR: Python 3 is required for check-helix-static-gates.sh." >&2
  exit 1
fi
"$PYTHON" "$ROOT/scripts/check-helix-roofline.py"

echo ""
echo "=== [Static Gate 3/7] Hot-Path SIMD / SWAR Instruction Budgets ==="
CC="$CC" PYTHON="$PYTHON" "$ROOT/scripts/check-helix-mca.sh"

echo ""
echo "=== [Static Gate 4/7] Single-Threaded NO_MMU 0-OS-VM/0-Pthread Symbol Purity ==="
NOMMU_DIR="$TMPWORK/nommu_objs"
mkdir -p "$NOMMU_DIR"
PIDS=()
FAIL=0
COUNT=0
for f in "$HELIX_DIR"/*.c; do
  obj="$NOMMU_DIR/$(basename "$f" .c).o"
  "$CC" -std=gnu11 -O2 -Wall -Wextra -Wthread-safety -Werror \
    -Wno-unused-parameter -Wno-sign-compare \
    "${GC_COMMON_DEFS[@]}" -DSCALANATIVE_GC_HELIX_NO_MMU=1 \
    "${INC_FLAGS[@]}" -c "$f" -o "$obj" &
  PIDS+=("$!")
  COUNT=$((COUNT + 1))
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
if [[ "$FAIL" -ne 0 || "$COUNT" -eq 0 ]]; then
  echo "FAIL [Static Gate 4/7]: ST NO_MMU compile failed (count=$COUNT)." >&2
  exit 1
fi
NM_BIN="$(command -v nm || command -v llvm-nm || true)"
if [[ -z "$NM_BIN" ]]; then
  echo "FAIL [Static Gate 4/7]: neither nm nor llvm-nm found in PATH." >&2
  exit 1
fi
if ! NM_OUT="$("$NM_BIN" -u "$NOMMU_DIR"/*.o)"; then
  echo "FAIL [Static Gate 4/7]: $NM_BIN -u failed on ST NO_MMU objects." >&2
  exit 1
fi
FORBIDDEN_SYMS="$(printf '%s\n' "$NM_OUT" | grep -E '(^|[[:space:]])_?(mmap(64)?|munmap|madvise|posix_madvise|mprotect|(mach_)?vm_(allocate|deallocate|protect|map)|pthread_[A-Za-z0-9_]+|sem_[A-Za-z0-9_]+)(@|$)' || true)"
if [[ -n "$FORBIDDEN_SYMS" ]]; then
  echo "FAIL [Static Gate 4/7]: Forbidden OS-VM/pthread symbols in ST NO_MMU objects:" >&2
  echo "$FORBIDDEN_SYMS" >&2
  exit 1
fi
echo "  [PASS] Compiled $COUNT Helix TUs in ST NO_MMU mode with 0 OS-VM/pthread symbols."

echo ""
echo "=== [Static Gate 5/7] Embedded Playdate Cortex-M7 Freestanding & 32-bit Targets ==="
M7_INC="$TMPWORK/m7_freestanding_inc"
mkdir -p "$M7_INC"
cat > "$M7_INC/string.h" <<'EOF'
#ifndef M7_FREESTANDING_STRING_H
#define M7_FREESTANDING_STRING_H
#include <stddef.h>
void *memcpy(void *dst, const void *src, size_t n);
void *memmove(void *dst, const void *src, size_t n);
void *memset(void *dst, int c, size_t n);
#endif
EOF
M7_FLAGS=(
  -target armv7em-none-eabi -mcpu=cortex-m7 -mthumb -mfpu=fpv5-sp-d16 -mfloat-abi=hard
  -ffreestanding -fsyntax-only -std=gnu11 -Wall -Wextra -Werror -Wno-unused-parameter -Wno-sign-compare
  "${GC_COMMON_DEFS[@]}" -DSCALANATIVE_GC_HELIX_NO_MMU=1 -DHELIX_POLICY_NO_GROUPING=1
  -isystem "$M7_INC"
  "${INC_FLAGS[@]}"
)
"$CC" "${M7_FLAGS[@]}" "$HELIX_DIR/HelixPolicy.c"
"$CC" "${M7_FLAGS[@]}" "$HELIX_DIR/HelixPlatformPolicy.c"
M7_PROBE="$TMPWORK/m7_freestanding_probe.c"
cat > "$M7_PROBE" <<'EOF'
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include "HelixConstants.h"
#include "HelixBitmap.h"
#include "HelixFreqSketch.h"
#include "HelixDecayWheel.h"
#include "HelixSimd.h"

uint32_t m7_probe_check(const uint8_t *cards, size_t start, size_t end) {
    return (uint32_t)HelixSimd_FindNextDirtyCard(cards, start, end);
}
_Static_assert(HELIX_CACHE_LINE_SIZE == 32,
               "Playdate Cortex-M7 must select 32-byte L1D cache line");
EOF
"$CC" "${M7_FLAGS[@]}" "$M7_PROBE"

CL_PROBE="$TMPWORK/cacheline_matrix_probe.c"
cat > "$CL_PROBE" <<'EOF'
#include "HelixCacheLine.h"
_Static_assert(HELIX_CACHE_LINE_SIZE == EXPECTED_HELIX_CL,
               "Target CPU HELIX_CACHE_LINE_SIZE mismatch");
EOF
CL_PROBED=0
for spec in \
  "x86_64-unknown-linux-gnu:64" \
  "i686-unknown-linux-gnu:64" \
  "aarch64-unknown-linux-gnu:64" \
  "armv7-unknown-linux-gnueabihf:64" \
  "riscv64-unknown-linux-gnu:64" \
  "loongarch64-unknown-linux-gnu:64" \
  "x86_64-pc-windows-msvc:64" \
  "aarch64-pc-windows-msvc:64" \
  "x86_64-unknown-freebsd:64" \
  "x86_64-apple-darwin:64" \
  "arm64-apple-darwin:128" \
  "arm64_32-apple-watchos8.0:128" \
  "armv7k-apple-watchos8.0:64" \
  "powerpc64-unknown-linux-gnu:128" \
  "powerpc64le-unknown-linux-gnu:128" \
  "s390x-unknown-linux-gnu:256" \
  "armv6m-none-eabi:32" \
  "armv7em-none-eabi:32" \
  "thumbv7em-none-eabi:32" \
  "armv8m.main-none-eabi:32"; do
  tgt="${spec%%:*}"
  exp_cl="${spec##*:}"
  if [[ "$tgt" == loongarch64-* ]] && \
     ! "$CC" -target "$tgt" -ffreestanding -fsyntax-only -x c /dev/null 2>/dev/null; then
    continue
  fi
  extra_flags=()
  if [[ "$tgt" == "armv6m-none-eabi" ]]; then
    extra_flags=(-mcpu=cortex-m0 -mthumb)
  elif [[ "$tgt" == "armv7em-none-eabi" || "$tgt" == "thumbv7em-none-eabi" ]]; then
    extra_flags=(-mcpu=cortex-m7 -mthumb)
  elif [[ "$tgt" == "armv8m.main-none-eabi" ]]; then
    extra_flags=(-mcpu=cortex-m33 -mthumb)
  fi
  "$CC" -target "$tgt" ${extra_flags[@]+"${extra_flags[@]}"} -ffreestanding -fsyntax-only \
    -Wno-incompatible-sysroot -std=c11 -Wall -Wextra -Werror \
    -DSCALANATIVE_GC_HELIX "-DEXPECTED_HELIX_CL=$exp_cl" "-I$HELIX_DIR" "$CL_PROBE"
  CL_PROBED=$((CL_PROBED + 1))
done
echo "  [PASS] Bare-metal Playdate ARM Cortex-M7 freestanding check + ${CL_PROBED}-CPU HELIX_CACHE_LINE_SIZE dispatch matrix (32/64/128/256B)."

if [[ "$HOST_OS" == "darwin" ]]; then
  PIDS=()
  FAIL=0
  for tgt in armv7k-apple-watchos8.0 arm64_32-apple-watchos8.0; do
    for mode in -DSCALANATIVE_MULTITHREADING_ENABLED -DSCALANATIVE_GC_HELIX_NO_MMU=1; do
      for f in "$HELIX_DIR"/*.c; do
        "$CC" -fsyntax-only -Wno-incompatible-sysroot -target "$tgt" \
          -Wall -Wextra -Wthread-safety -Werror -Wno-unused-parameter -Wno-sign-compare \
          "${GC_COMMON_DEFS[@]}" "$mode" \
          "-I$ROOT/nativelib/src/main/resources/scala-native/gc" \
          -isystem "$ROOT/nativelib/src/main/resources/scala-native" \
          "$f" &
        PIDS+=("$!")
        if [[ "${#PIDS[@]}" -ge "$JOBS" ]]; then
          for pid in "${PIDS[@]}"; do
            if ! wait "$pid"; then FAIL=1; fi
          done
          PIDS=()
        fi
      done
    done
  done
  if [[ "${#PIDS[@]}" -gt 0 ]]; then
    for pid in "${PIDS[@]}"; do
      if ! wait "$pid"; then FAIL=1; fi
    done
    PIDS=()
  fi
  if [[ "$FAIL" -ne 0 ]]; then
    echo "FAIL [Static Gate 5/7]: WatchOS 32-bit ILP32 audit failed." >&2
    exit 1
  fi
  echo "  [PASS] Apple WatchOS 32-bit ILP32 (armv7k + arm64_32, MT + ST NO_MMU) syntax audit."
fi

echo ""
echo "=== [Static Gate 6/7] Clang Static Analyzer (clang --analyze, 0 warnings) ==="
CSA_DIR="$TMPWORK/csa"
mkdir -p "$CSA_DIR"
CSA_LOGS=()
CSA_NAMES=()
CSA_RCS=()
PIDS=()
BATCH_IDXS=()
CSA_IDX=0
for f in "$HELIX_DIR"/*.c; do
  base="$(basename "$f")"
  log="$CSA_DIR/${CSA_IDX}_${base}.log"
  plist="$CSA_DIR/${CSA_IDX}_${base}.plist"
  CSA_LOGS+=("$log")
  CSA_NAMES+=("$base")
  CSA_RCS+=(0)
  cur_idx="$CSA_IDX"
  CSA_IDX=$((CSA_IDX + 1))
  "$CC" --analyze -Xanalyzer -analyzer-output=text -std=gnu11 \
    "${GC_COMMON_DEFS[@]}" -DSCALANATIVE_MULTITHREADING_ENABLED \
    "${INC_FLAGS[@]}" \
    -o "$plist" "$f" >"$log" 2>&1 &
  PIDS+=("$!")
  BATCH_IDXS+=("$cur_idx")
  if [[ "${#PIDS[@]}" -ge "$JOBS" ]]; then
    for ((bi = 0; bi < ${#PIDS[@]}; bi++)); do
      set +e
      wait "${PIDS[$bi]}"
      CSA_RCS[${BATCH_IDXS[$bi]}]=$?
      set -e
    done
    PIDS=()
    BATCH_IDXS=()
  fi
done
if [[ "${#PIDS[@]}" -gt 0 ]]; then
  for ((bi = 0; bi < ${#PIDS[@]}; bi++)); do
    set +e
    wait "${PIDS[$bi]}"
    CSA_RCS[${BATCH_IDXS[$bi]}]=$?
    set -e
  done
  PIDS=()
  BATCH_IDXS=()
fi
CSA_FAIL=0
for ((i = 0; i < CSA_IDX; i++)); do
  if [[ "${CSA_RCS[$i]}" -ne 0 ]] || grep -qE "warning:|error:" "${CSA_LOGS[$i]}"; then
    echo "FAIL [Static Gate 6/7]: Clang Static Analyzer failed in ${CSA_NAMES[$i]} (rc=${CSA_RCS[$i]}):" >&2
    cat "${CSA_LOGS[$i]}" >&2
    CSA_FAIL=1
  fi
done
if [[ "$CSA_FAIL" -ne 0 || "$CSA_IDX" -eq 0 ]]; then
  exit 1
fi
echo "  [PASS] Clang Static Analyzer verified $CSA_IDX Helix C TUs with 0 warnings."

echo ""
echo "=== [Static Gate 6b] Exact In-Flight Exception Root Whitebox Check (eh.c) ==="
if [[ "$HOST_OS" == "windows" ]]; then
  echo "  [INFO] Skipping POSIX libunwind eh_inflight_root_test on Windows host."
else
  EH_BIN="$TMPWORK/eh_inflight_root_test"
  EH_LINK_LOG="$TMPWORK/eh_link.log"
  EH_LINK_FLAGS=()
  if [[ "$HOST_OS" == "linux" ]]; then
    EH_LINK_FLAGS=(-ffunction-sections -Wl,--gc-sections)
  fi
  # Without Helix, with Helix, and with the exception handed over at the landing
  # pad; each with and without multi-shot continuations.
  for eh_defs in "" \
    "-DSCALANATIVE_GC_HELIX -DSCALANATIVE_HELIX_POST_OPT_SP" \
    "-DSCALANATIVE_GC_HELIX -DSCALANATIVE_HELIX_POST_OPT_SP -DSCALANATIVE_HELIX_TOKEN_LP"; do
    for eh_extra_def in "" "-D__SCALANATIVE_DELIMCC_MULTISHOT"; do
      read -r -a eh_def_arr <<<"$eh_defs $eh_extra_def"
      if ! "$CC" -std=gnu11 -O2 -Wall -Wextra -Werror -Wno-unused-parameter \
        "${eh_def_arr[@]+"${eh_def_arr[@]}"}" \
        "${EH_LINK_FLAGS[@]+"${EH_LINK_FLAGS[@]}"}" \
        -I"$ROOT/nativelib/src/main/resources/scala-native" \
        -I"$ROOT/nativelib/src/main/resources/scala-native/gc" \
        -I"$ROOT/nativelib/src/main/resources/scala-native/platform/posix/libunwind" \
        "$ROOT/nativelib/src/test/c/eh_inflight_root_test.c" \
        "$ROOT/nativelib/src/main/resources/scala-native/gc/shared/GCHooks.c" \
        -lpthread -o "$EH_BIN" >"$EH_LINK_LOG" 2>&1; then
        cat "$EH_LINK_LOG" >&2
        exit 1
      fi
      helix_check_linker_warnings "$EH_LINK_LOG" "eh_inflight_root_test"
      "$EH_BIN"
    done
  done
fi

echo ""
echo "=== [Static Gate 6b2] Async-Signal-Safe StackTrace & SymbolTable Whitebox Check ==="
if [[ "$HOST_OS" == "windows" ]]; then
  echo "  [INFO] Skipping POSIX libunwind stacktrace_signal_test on Windows host."
else
  ST_DIR="$TMPWORK/stacktrace_gate"
  mkdir -p "$ST_DIR"
  CXX_CAND="${CXX:-}"
  if [[ -z "$CXX_CAND" ]]; then
    CC_BASE="$(basename "$CC")"
    CXX_TRY=""
    case "$CC_BASE" in
      *clang*) CXX_TRY="$(dirname "$CC")/${CC_BASE/clang/clang++}" ;;
      *gcc*)   CXX_TRY="$(dirname "$CC")/${CC_BASE/gcc/g++}" ;;
    esac
    if [[ -n "$CXX_TRY" && "$CXX_TRY" != "$CC" && -x "$CXX_TRY" ]]; then
      CXX_CAND="$CXX_TRY"
    else
      CXX_CAND="$(command -v clang++ || command -v g++ || command -v c++ || true)"
    fi
  fi
  if [[ -z "$CXX_CAND" ]]; then
    echo "FAIL [Static Gate 6b2]: C++ compiler (clang++/c++) required to build vendored libunwind." >&2
    exit 1
  fi
  ST_CFLAGS=(
    -std=gnu11 -O2 -Wall -Wextra -Werror -Wno-unused-parameter -fno-omit-frame-pointer
    -D_LIBUNWIND_IS_NATIVE_ONLY -DSCALANATIVE_MULTITHREADING_ENABLED
    -I"$ROOT/nativelib/src/main/resources/scala-native"
    -I"$ROOT/nativelib/src/main/resources/scala-native/gc"
    -I"$ROOT/nativelib/src/main/resources/scala-native/platform/posix/libunwind"
  )
  "$CC" "${ST_CFLAGS[@]}" -c "$ROOT/nativelib/src/main/resources/scala-native/StackTrace.c" -o "$ST_DIR/StackTrace.o"
  "$CC" "${ST_CFLAGS[@]}" -c "$ROOT/nativelib/src/main/resources/scala-native/symbolTable.c" -o "$ST_DIR/symbolTable.o"
  "$CC" "${ST_CFLAGS[@]}" -c "$ROOT/nativelib/src/main/resources/scala-native/platform/posix/unwind.c" -o "$ST_DIR/unwind.o"
  "$CC" "${ST_CFLAGS[@]}" -c "$ROOT/nativelib/src/main/resources/scala-native/stackOverflowGuards.c" -o "$ST_DIR/stackOverflowGuards.o"
  "$CC" "${ST_CFLAGS[@]}" -S -emit-llvm "$ROOT/nativelib/src/main/resources/scala-native/stackOverflowGuards.c" -o "$ST_DIR/stackOverflowGuards.ll"

  SYM_P=""
  if [[ "$HOST_OS" == "darwin" ]]; then
    SYM_P="_"
  fi
  ST_NM_OUT="$("$NM_BIN" -u "$ST_DIR/StackTrace.o" "$ST_DIR/symbolTable.o" "$ST_DIR/unwind.o")"
  ST_FORBIDDEN="$(printf '%s\n' "$ST_NM_OUT" | grep -E "(^|[[:space:]])${SYM_P}((v?f|v?sn|v?s|v?d)?printf|puts|fputs|fputc|putc|fwrite|fflush|flockfile|perror|malloc|calloc|realloc|free|exit|pthread_(mutex|rwlock|once)[A-Za-z0-9_]*)(@|$)" || true)"
  if [[ -n "$ST_FORBIDDEN" ]]; then
    echo "FAIL [Static Gate 6b2]: Non-async-signal-safe symbols in StackTrace/symbolTable/unwind objects:" >&2
    echo "$ST_FORBIDDEN" >&2
    exit 1
  fi

  # Transitive LLVM IR call-graph check on @stackOverflowHandler in stackOverflowGuards.c
  # (isolating the signal handler closure from non-signal startup/close malloc/free/perror/exit).
  "$PYTHON" - "$ST_DIR/stackOverflowGuards.ll" <<'PY'
import re, sys
from collections import deque
from pathlib import Path

ir = Path(sys.argv[1]).read_text()
defs = {}
cur_fn = None
def_re = re.compile(r"^define\b[^@]*@([A-Za-z0-9_.$]+)\(")
call_re = re.compile(r'\bcall\b[^@]*@"?(?:\\01_?)?([A-Za-z0-9_.$]+)"?\(')
for line in ir.splitlines():
    m = def_re.match(line)
    if m:
        cur_fn = m.group(1)
        defs.setdefault(cur_fn, set())
        continue
    if cur_fn is not None:
        if line.startswith("}"):
            cur_fn = None
            continue
        for cm in call_re.finditer(line):
            defs[cur_fn].add(cm.group(1))

if "stackOverflowHandler" not in defs:
    sys.stderr.write("FAIL [Static Gate 6b2]: @stackOverflowHandler not found in stackOverflowGuards.ll\n")
    sys.exit(1)

forbidden_re = re.compile(
    r"^((v?f|v?sn|v?s|v?d)?printf|puts|fputs|fputc|putc|fwrite|fflush|flockfile|"
    r"perror|malloc|calloc|realloc|free|exit|pthread_(mutex|rwlock|once)[A-Za-z0-9_]*)$"
)
seen = {"stackOverflowHandler"}
q = deque(["stackOverflowHandler"])
bad = []
while q:
    fn = q.popleft()
    for callee in sorted(defs.get(fn, ())):
        clean = callee
        if forbidden_re.match(clean):
            bad.append(f"{fn} -> {callee}")
        if callee in defs and callee not in seen:
            seen.add(callee)
            q.append(callee)
if bad:
    sys.stderr.write("FAIL [Static Gate 6b2]: Non-async-signal-safe call(s) reachable from stackOverflowHandler:\n")
    for b in bad:
        sys.stderr.write("  " + b + "\n")
    sys.exit(1)
PY

  "$CXX_CAND" -std=c++14 -fsyntax-only -Wall -Wextra -Werror -Wno-unused-parameter \
    -DSCALANATIVE_USING_CPP_EXCEPTIONS -DSCALANATIVE_GC_HELIX \
    -I"$ROOT/nativelib/src/main/resources/scala-native" \
    -I"$ROOT/nativelib/src/main/resources/scala-native/gc" \
    -I"$ROOT/nativelib/src/main/resources/scala-native/platform/posix/libunwind" \
    "$ROOT/nativelib/src/main/resources/scala-native/eh.cpp"
  "$CXX_CAND" -std=c++14 -fsyntax-only -Wall -Wextra -Werror -Wno-unused-parameter \
    -DSCALANATIVE_USING_CPP_EXCEPTIONS -DSCALANATIVE_GC_HELIX \
    -DSCALANATIVE_HELIX_TOKEN_LP -DSCALANATIVE_HELIX_POST_OPT_SP \
    -I"$ROOT/nativelib/src/main/resources/scala-native" \
    -I"$ROOT/nativelib/src/main/resources/scala-native/gc" \
    -I"$ROOT/nativelib/src/main/resources/scala-native/platform/posix/libunwind" \
    "$ROOT/nativelib/src/main/resources/scala-native/eh.cpp"

  "$CXX_CAND" -std=c++14 -O2 -fno-exceptions -fno-rtti -fno-omit-frame-pointer \
    -D_LIBUNWIND_IS_NATIVE_ONLY \
    -I"$ROOT/nativelib/src/main/resources/scala-native/platform/posix/libunwind" \
    -c "$ROOT/nativelib/src/main/resources/scala-native/platform/posix/libunwind/libunwind.cpp" \
    -o "$ST_DIR/libunwind.o"
  "$CXX_CAND" -std=c++14 -O2 -fno-exceptions -fno-rtti -fno-omit-frame-pointer \
    -D_LIBUNWIND_IS_NATIVE_ONLY \
    -I"$ROOT/nativelib/src/main/resources/scala-native/platform/posix/libunwind" \
    -c "$ROOT/nativelib/src/main/resources/scala-native/platform/posix/libunwind/Unwind-EHABI.cpp" \
    -o "$ST_DIR/Unwind-EHABI.o"
  "$CC" -std=gnu11 -O2 -fno-omit-frame-pointer -D_LIBUNWIND_IS_NATIVE_ONLY \
    -I"$ROOT/nativelib/src/main/resources/scala-native/platform/posix/libunwind" \
    -c "$ROOT/nativelib/src/main/resources/scala-native/platform/posix/libunwind/UnwindLevel1.c" \
    -o "$ST_DIR/UnwindLevel1.o"
  "$CC" -O2 -fno-omit-frame-pointer -D_LIBUNWIND_IS_NATIVE_ONLY \
    -I"$ROOT/nativelib/src/main/resources/scala-native/platform/posix/libunwind" \
    -c "$ROOT/nativelib/src/main/resources/scala-native/platform/posix/libunwind/UnwindRegistersSave.S" \
    -o "$ST_DIR/UnwindRegistersSave.o"
  "$CC" -O2 -fno-omit-frame-pointer -D_LIBUNWIND_IS_NATIVE_ONLY \
    -I"$ROOT/nativelib/src/main/resources/scala-native/platform/posix/libunwind" \
    -c "$ROOT/nativelib/src/main/resources/scala-native/platform/posix/libunwind/UnwindRegistersRestore.S" \
    -o "$ST_DIR/UnwindRegistersRestore.o"

  ST_EXPORT_FLAGS=(-rdynamic)
  if [[ "$HOST_OS" == "darwin" ]]; then
    ST_EXPORT_FLAGS=(-Wl,-export_dynamic)
  fi
  ST_LINK_LOG="$ST_DIR/st_link.log"
  ST_BIN="$ST_DIR/stacktrace_signal_test"
  if ! "$CC" "${ST_CFLAGS[@]}" "${ST_EXPORT_FLAGS[@]}" \
    "$ROOT/nativelib/src/test/c/stacktrace_signal_test.c" \
    "$ST_DIR/StackTrace.o" "$ST_DIR/symbolTable.o" "$ST_DIR/unwind.o" \
    "$ST_DIR/libunwind.o" "$ST_DIR/Unwind-EHABI.o" "$ST_DIR/UnwindLevel1.o" \
    "$ST_DIR/UnwindRegistersSave.o" "$ST_DIR/UnwindRegistersRestore.o" \
    -ldl -lpthread -o "$ST_BIN" >"$ST_LINK_LOG" 2>&1; then
    cat "$ST_LINK_LOG" >&2
    exit 1
  fi
  helix_check_linker_warnings "$ST_LINK_LOG" "stacktrace_signal_test"
  "$ST_BIN"

  # Verify C++ exception backend (`eh.cpp`) under -Wall -Wextra -Werror (with
  # and without multishot continuations) and run its continuation-escape root &
  # ABI whitebox test.
  for cxx_eh_def in \
    "" \
    "-D__SCALANATIVE_DELIMCC_MULTISHOT" \
    "-DSCALANATIVE_GC_HELIX -DSCALANATIVE_HELIX_TOKEN_LP -DSCALANATIVE_HELIX_POST_OPT_SP" \
    "-DSCALANATIVE_GC_HELIX -DSCALANATIVE_HELIX_TOKEN_LP -DSCALANATIVE_HELIX_POST_OPT_SP -D__SCALANATIVE_DELIMCC_MULTISHOT"; do
    cxx_def_arr=()
    if [[ -n "$cxx_eh_def" ]]; then
      read -r -a cxx_def_arr <<<"$cxx_eh_def"
    fi
    "$CXX_CAND" -std=c++14 -fsyntax-only -Wall -Wextra -Werror \
      -DSCALANATIVE_USING_CPP_EXCEPTIONS \
      "${cxx_def_arr[@]+"${cxx_def_arr[@]}"}" \
      -I"$ROOT/nativelib/src/main/resources/scala-native" \
      -I"$ROOT/nativelib/src/main/resources/scala-native/gc" \
      -I"$ROOT/nativelib/src/main/resources/scala-native/platform/posix/libunwind" \
      "$ROOT/nativelib/src/main/resources/scala-native/eh.cpp"
  done
  EH_CPP_BIN="$ST_DIR/eh_cpp_escape_test"
  EH_CPP_LOG="$ST_DIR/eh_cpp_link.log"
  for cpp_test_def in "" "-DSCALANATIVE_GC_HELIX"; do
    cpp_test_arr=()
    if [[ -n "$cpp_test_def" ]]; then
      cpp_test_arr=("$cpp_test_def")
    fi
    if ! "$CXX_CAND" -std=c++14 -O2 -Wall -Wextra -Werror \
      "${cpp_test_arr[@]+"${cpp_test_arr[@]}"}" \
      "${EH_LINK_FLAGS[@]+"${EH_LINK_FLAGS[@]}"}" \
      -I"$ROOT/nativelib/src/main/resources/scala-native" \
      -I"$ROOT/nativelib/src/main/resources/scala-native/gc" \
      -I"$ROOT/nativelib/src/main/resources/scala-native/platform/posix/libunwind" \
      "$ROOT/nativelib/src/test/c/eh_cpp_escape_test.cpp" \
      -lpthread -o "$EH_CPP_BIN" >"$EH_CPP_LOG" 2>&1; then
      cat "$EH_CPP_LOG" >&2
      exit 1
    fi
    helix_check_linker_warnings "$EH_CPP_LOG" "eh_cpp_escape_test"
    "$EH_CPP_BIN"
  done

  # Verify Windows 64-bit MSVC landing-pad EH (`platform/windows/eh.c`) under
  # -Wall -Wextra -Werror (with and without multishot continuations) and run
  # its moving-GC root relocation & continuation-escape whitebox test.
  WIN_EH_ARCH="$(uname -m)"
  if [[ "$WIN_EH_ARCH" == "x86_64" || "$WIN_EH_ARCH" == "arm64" || "$WIN_EH_ARCH" == "aarch64" ]]; then
    "$CC" -std=gnu11 -fsyntax-only -Wall -Wextra -Werror -Wno-unknown-pragmas \
      -D_WIN32 -D'__declspec(x)=' \
      -I"$ROOT/nativelib/src/test/c/win_eh_mock" \
      -I"$ROOT/nativelib/src/main/resources/scala-native" \
      -I"$ROOT/nativelib/src/main/resources/scala-native/gc" \
      "$ROOT/nativelib/src/main/resources/scala-native/platform/windows/eh.c"
    EH_WIN_BIN="$ST_DIR/eh_windows_root_test"
    EH_WIN_LOG="$ST_DIR/eh_win_link.log"
    if ! "$CC" -std=gnu11 -O2 -Wall -Wextra -Werror -Wno-unknown-pragmas \
      "${EH_LINK_FLAGS[@]+"${EH_LINK_FLAGS[@]}"}" \
      -I"$ROOT/nativelib/src/test/c/win_eh_mock" \
      -I"$ROOT/nativelib/src/main/resources/scala-native" \
      -I"$ROOT/nativelib/src/main/resources/scala-native/gc" \
      "$ROOT/nativelib/src/test/c/eh_windows_root_test.c" \
      -o "$EH_WIN_BIN" >"$EH_WIN_LOG" 2>&1; then
      cat "$EH_WIN_LOG" >&2
      exit 1
    fi
    helix_check_linker_warnings "$EH_WIN_LOG" "eh_windows_root_test"
    "$EH_WIN_BIN"
  fi
fi

echo ""
echo "=== [Static Gate 6c] STW/TTSP Forensic Classifier & Regression Gate Self-Test ==="
"$PYTHON" "$ROOT/scripts/check-helix-ttsp-gate.py" --self-test

echo ""
echo "=== [Static Gate 6d] Env Registry Drift, Compat Expiry & Benchmark Hygiene Gate ==="
"$PYTHON" "$ROOT/scripts/check-helix-hygiene.py" --root "$ROOT" --self-test

echo ""
echo "=== [Static Gate 7/7] LLVM IR Transitive Call-Graph Gate (Signal / Barrier / STW) ==="
"$PYTHON" "$ROOT/scripts/check-helix-calls.py" --cc "$CC" --root "$ROOT" --jobs "$JOBS"

echo ""
echo "=== ALL HELIX GC STATIC, EMBEDDED & ANALYZER GATES PASSED ==="

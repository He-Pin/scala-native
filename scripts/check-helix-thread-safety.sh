#!/usr/bin/env bash
set -euo pipefail

# =============================================================================
# Helix GC Zero-Drift Compile-Time Thread-Safety & Availability Gate
# =============================================================================
# Gate A (Negative Self-Test): proves Clang `-Wthread-safety -Werror` catches:
#   1. Calling `helix_cond_wait` without holding the paired `helix_mutex_t`
#   2. Missing `helix_mutex_unlock` (mutex leak)
#   3. Calling a `HELIX_REQUIRES(m)` helper without holding `m`
#   4. Calling a `HELIX_EXCLUDES(m)` helper while holding `m` (AB-BA guard)
#   5. Accessing a static global `HELIX_GUARDED_BY(m)` without holding `m`
#
# Gate B (Production Audit): syntax-checks every `gc/helix/*.c` TU under BOTH
#   wide 64-bit and compressed-refs-on-64-bit configurations with:
#   `-Wall -Wextra -Wthread-safety -Wunguarded-availability-new -Werror`
#   (plus `-mmacosx-version-min=10.13` on macOS hosts to verify OS availability
#   guards on `os_signpost` and `os_sync_wait_on_address`).

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
source "$ROOT/scripts/helix-host-resources.sh"
HOST_OS="$(helix_detect_os)"
CC="${CC:-$(helix_detect_clang 2>/dev/null || true)}"
if [[ -z "$CC" ]] || ! "$CC" --version 2>/dev/null | grep -qi clang; then
  echo "ERROR: Clang is required for -Wthread-safety verification." >&2
  exit 1
fi

INC_FLAGS=(
  "-I$ROOT/nativelib/src/main/resources/scala-native"
  "-I$ROOT/nativelib/src/main/resources/scala-native/gc"
  "-I$ROOT/nativelib/src/main/resources/scala-native/gc/helix"
)

echo "=== [Thread-Safety Gate A] Negative Self-Tests (Clang -Wthread-safety -Werror) ==="
run_neg() {
  local label="$1"
  local snippet="$2"
  set +e
  out="$(printf '%s\n' "$snippet" | "$CC" -x c -std=gnu11 -Wthread-safety -Werror -fsyntax-only \
    -DSCALANATIVE_GC_HELIX -DSCALANATIVE_MULTITHREADING_ENABLED "${INC_FLAGS[@]}" - 2>&1)"
  rc=$?
  set -e
  if [[ "$rc" -eq 0 ]]; then
    echo "FAIL [Thread-Safety Gate A]: '$label' unexpectedly compiled without error!" >&2
    exit 1
  fi
  if ! printf '%s\n' "$out" | grep -qE '\[-Werror,-Wthread-safety|\[-Wthread-safety'; then
    echo "FAIL [Thread-Safety Gate A]: '$label' failed without -Wthread-safety diagnostic:" >&2
    echo "$out" >&2
    exit 1
  fi
  echo "  [Self-Test PASS] Rejected $label"
}

run_neg "unlocked helix_cond_wait" '
#include "HelixSyncPrimitives.h"
static helix_mutex_t mu;
static helix_cond_t cv;
void bad_cond(void) { helix_cond_wait(&cv, &mu); }
'

run_neg "mutex leak (missing unlock)" '
#include "HelixSyncPrimitives.h"
static helix_mutex_t mu;
void bad_leak(void) { helix_mutex_lock(&mu); }
'

run_neg "unlocked call to HELIX_REQUIRES helper" '
#include "HelixSyncPrimitives.h"
static helix_mutex_t mu;
static void helper(void) HELIX_REQUIRES(mu) {}
void bad_req(void) { helper(); }
'

run_neg "reentrant/AB-BA call to HELIX_EXCLUDES helper" '
#include "HelixSyncPrimitives.h"
static helix_mutex_t mu;
static void helper(void) HELIX_EXCLUDES(mu) {}
void bad_excl(void) { helix_mutex_lock(&mu); helper(); helix_mutex_unlock(&mu); }
'

run_neg "unlocked write to HELIX_GUARDED_BY global" '
#include "HelixSyncPrimitives.h"
static helix_mutex_t mu;
static int g_val HELIX_GUARDED_BY(mu);
void bad_global(void) { g_val = 42; }
'

echo ""
echo "=== [Thread-Safety Gate B] Production gc/helix/*.c Compile Audit ==="
BASE_FLAGS=(
  -fsyntax-only -std=gnu11 -Wall -Wextra -Wno-unused-parameter -Wno-sign-compare
  -Wthread-safety -Werror
  -DSCALANATIVE_GC_HELIX -DSCALANATIVE_MULTITHREADING_ENABLED
  -DSCALANATIVE_GC_USE_YIELDPOINT_TRAPS
  -DSCALANATIVE_GC_CONFIG_LOG_LEVEL=0
  -DSCALANATIVE_GC_CONFIG_TIME_RATIO=0.05
  -DSCALANATIVE_GC_CONFIG_MAX_FREE_RATIO=0.7
  -DSCALANATIVE_GC_CONFIG_FREE_RATIO=0.5
  -DSCALANATIVE_GC_CONFIG_SYNC_TIMEOUT_MS=5000
  -DSCALANATIVE_GC_CONFIG_SYNC_WARNING_INTERVAL_MS=1000
  -DSCALANATIVE_GC_CONFIG_STATS_ENABLED=1
  -DSCALANATIVE_GC_CONFIG_METRICS_ENABLED=1
  "${INC_FLAGS[@]}"
)
if [[ "$HOST_OS" == "darwin" ]]; then
  BASE_FLAGS+=(-Wunguarded-availability-new -mmacosx-version-min=10.13)
fi

NCPU="$(helix_detect_effective_cpus)"
MEM_GIB="$(helix_detect_effective_mem_gib)"
if [[ "${HELIX_TSA_JOBS+x}" == "x" ]]; then
  JOBS="$HELIX_TSA_JOBS"
  case "$JOBS" in
    ''|*[!0-9]*|??????????*) echo "ERROR: HELIX_TSA_JOBS must be an integer in 1..256, got '$JOBS'" >&2; exit 2 ;;
  esac
  JOBS=$((10#$JOBS))
  if [[ "$JOBS" -lt 1 || "$JOBS" -gt 256 ]]; then
    echo "ERROR: HELIX_TSA_JOBS must be in 1..256, got '$JOBS'" >&2
    exit 2
  fi
else
  JOBS="$(helix_calc_ram_jobs "$NCPU" "$MEM_GIB" 2 32)"
fi

COUNT=0
PIDS=()
cleanup_tsa() {
  if [[ "${#PIDS[@]}" -gt 0 ]]; then
    kill "${PIDS[@]}" 2>/dev/null || true
  fi
}
trap cleanup_tsa EXIT
trap 'cleanup_tsa; exit 130' INT
trap 'cleanup_tsa; exit 143' TERM
FAIL=0
for f in "$ROOT"/nativelib/src/main/resources/scala-native/gc/helix/*.c; do
  (
    "$CC" "${BASE_FLAGS[@]}" "$f" && \
    "$CC" "${BASE_FLAGS[@]}" -DSCALANATIVE_HELIX_COMPRESSED_REFS=1 -DSCALANATIVE_HELIX_COMPRESSED_SHIFT=3 "$f"
  ) &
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
if [[ "$FAIL" -ne 0 ]]; then
  echo "FAIL [Thread-Safety Gate B]: one or more Helix C TUs failed -Wthread-safety audit." >&2
  exit 1
fi
echo "  [Gate B PASS] Verified $COUNT Helix C translation units (wide + compressed, jobs=$JOBS) with -Wthread-safety -Werror."
echo "ALL HELIX GC THREAD-SAFETY & AVAILABILITY GATES PASSED."

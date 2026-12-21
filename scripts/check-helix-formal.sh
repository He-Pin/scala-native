#!/usr/bin/env bash
set -euo pipefail

MODE="full"
APALACHE_LENGTH="${APALACHE_LENGTH:-16}"

while [[ $# -gt 0 ]]; do
  case "$1" in
    --quick)
      MODE="quick"
      APALACHE_LENGTH="${APALACHE_LENGTH_QUICK:-10}"
      shift
      ;;
    --lean-only)
      MODE="lean-only"
      shift
      ;;
    -h|--help)
      cat <<'USAGE'
Usage: scripts/check-helix-formal.sh [--quick | --lean-only]

Verifies Helix GC's formal safety proofs for Cursor-Resumable Preemptive
Old Phase 4 with Full-Core Concurrent Young GC:
  1. Lean 4.19.0 machine-checked unbounded inductive proof (Core/Std only, zero sorry)
  2. Apalache 0.63.0 Snowcat typecheck + symbolic model check (Java 21+)

Environment overrides:
  LEAN_BIN         Path to Lean 4 binary
  APALACHE_BIN     Path to apalache-mc binary
  APALACHE_LENGTH  Bounded model-check trace length (default: 16, --quick: 10)
USAGE
      exit 0
      ;;
    *)
      echo "Unknown option: $1" >&2
      exit 2
      ;;
  esac
done

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
FORMAL_DIR="$ROOT/nativelib/src/test/formal/helix"
TLA_SPEC="$FORMAL_DIR/HelixConcurrentGC.tla"
TLA_CFG="$FORMAL_DIR/HelixConcurrentGC.cfg"
LEAN_SPEC="$FORMAL_DIR/HelixConcurrentGC.lean"

# --- Locate Lean 4.19.0 ---
if [[ -z "${LEAN_BIN:-}" ]]; then
  for candidate in \
    "$ROOT"/target/Debug/formal-tools/lean-extract/lean-4.19.0-*/bin/lean \
    "$(command -v lean 2>/dev/null || true)"; do
    if [[ -n "$candidate" && -x "$candidate" ]]; then
      LEAN_BIN="$candidate"
      break
    fi
  done
fi

if [[ -z "${LEAN_BIN:-}" || ! -x "$LEAN_BIN" ]]; then
  echo "ERROR: Lean 4 binary not found. Set LEAN_BIN or install Lean 4.19.0 under target/Debug/formal-tools/." >&2
  exit 1
fi

echo "=== [1/2] Lean 4 Unbounded Inductive Proof ==="
"$LEAN_BIN" --version
"$LEAN_BIN" "$LEAN_SPEC"

# Kernel axiom audit: reject sorryAx or any custom axiom
AXIOM_OUT="$(
  cat "$LEAN_SPEC" - <<'EOF' | "$LEAN_BIN" --stdin
#print axioms HelixConcurrentGC.evacActive_bitmask_abi
#print axioms HelixConcurrentGC.evacActive_clear_young_preserves_old
#print axioms HelixConcurrentGC.evacActive_clear_old_preserves_young
#print axioms HelixConcurrentGC.cyclePin_clear_young_preserves_old
#print axioms HelixConcurrentGC.cyclePin_clear_old_preserves_young
#print axioms HelixConcurrentGC.reachable_safe
#print axioms HelixConcurrentGC.preemptive_ygc_mid_phase4_reachable
EOF
)"
echo "$AXIOM_OUT"
if echo "$AXIOM_OUT" | grep -Eq 'sorryAx|Classical\.choice|Lean\.ofReduceBool|Lean\.trustCompiler'; then
  echo "ERROR: Unexpected or unsound axiom detected in Lean proof!" >&2
  exit 1
fi
echo "Lean 4 verification PASSED (zero sorry, constructive Core/Std axioms only)."

if [[ "$MODE" == "lean-only" ]]; then
  exit 0
fi

# --- Check Java >= 21 for Apalache 0.63.0 ---
if ! command -v java >/dev/null 2>&1; then
  echo "ERROR: Java 21+ is required to run Apalache 0.63.0." >&2
  exit 1
fi
JAVA_VER_RAW="$(java -version 2>&1 | head -n 1)"
JAVA_MAJOR="$(echo "$JAVA_VER_RAW" | sed -E 's/.*"([0-9]+)(\.[0-9]+)?.*/\1/')"
if [[ -z "$JAVA_MAJOR" || "$JAVA_MAJOR" -lt 21 ]]; then
  echo "ERROR: Apalache 0.63.0 requires Java >= 21, found: $JAVA_VER_RAW" >&2
  exit 1
fi

# --- Locate Apalache 0.63.0 ---
if [[ -z "${APALACHE_BIN:-}" ]]; then
  for candidate in \
    "$ROOT/target/Debug/formal-tools/apalache-extract/apalache-0.63.0/bin/apalache-mc" \
    "$(command -v apalache-mc 2>/dev/null || true)"; do
    if [[ -n "$candidate" && -x "$candidate" ]]; then
      APALACHE_BIN="$candidate"
      break
    fi
  done
fi

if [[ -z "${APALACHE_BIN:-}" || ! -x "$APALACHE_BIN" ]]; then
  echo "ERROR: apalache-mc binary not found. Set APALACHE_BIN or install Apalache 0.63.0 under target/Debug/formal-tools/." >&2
  exit 1
fi

OUT_BASE="$ROOT/target/Debug/formal-runs"
mkdir -p "$OUT_BASE"
RUN_DIR="$(mktemp -d "$OUT_BASE/apalache.XXXXXX")"
trap 'rm -rf "$RUN_DIR"' EXIT

echo "=== [2/2] Apalache Symbolic Model Check (Java $JAVA_MAJOR, length=$APALACHE_LENGTH) ==="
"$APALACHE_BIN" version
"$APALACHE_BIN" typecheck --out-dir="$RUN_DIR/typecheck" "$TLA_SPEC"
"$APALACHE_BIN" check \
  --out-dir="$RUN_DIR/check" \
  --config="$TLA_CFG" \
  --smt-encoding=arrays \
  --length="$APALACHE_LENGTH" \
  "$TLA_SPEC"

if [[ "$MODE" == "quick" ]]; then
  echo "=== [2b] Apalache Deep Randomized Simulation (length=24, max-run=40) ==="
  "$APALACHE_BIN" simulate \
    --out-dir="$RUN_DIR/simulate" \
    --config="$TLA_CFG" \
    --smt-encoding=arrays \
    --length=24 \
    --max-run=40 \
    "$TLA_SPEC"
fi

echo "ALL HELIX GC FORMAL VERIFICATION CHECKS PASSED."

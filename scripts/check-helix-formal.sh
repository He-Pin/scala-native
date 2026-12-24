#!/usr/bin/env bash
set -euo pipefail

MODE="full"
APALACHE_LENGTH="${APALACHE_LENGTH:-16}"
WORKSPAN_LENGTH="${WORKSPAN_LENGTH:-16}"

while [[ $# -gt 0 ]]; do
  case "$1" in
    --quick)
      MODE="quick"
      APALACHE_LENGTH="${APALACHE_LENGTH_QUICK:-10}"
      WORKSPAN_LENGTH="${WORKSPAN_LENGTH_QUICK:-10}"
      shift
      ;;
    --lean-only)
      MODE="lean-only"
      shift
      ;;
    -h|--help)
      cat <<'USAGE'
Usage: scripts/check-helix-formal.sh [--quick | --lean-only]

Verifies Helix GC's 6-layer formal safety & quantitative verification gates:
  1. Lean 4.19.0 unbounded inductive safety proofs (HelixConcurrentGC.lean, HelixPinRescue.lean, HelixDeltaDemotion.lean, zero sorry)
  2. Lean 4.19.0 unbounded Brent Work-Span & Two-Gear proof (HelixWorkSpan.lean, zero sorry)
  3. Z3 SMT adversarial topology counterexample search & 5-topology simulator (check-helix-workspan.py)
  4. Layer 5 multi-cycle Pacing & Grouping DES + Hypothesis phase-transition fuzzer (check-helix-pacing.py)
  4b. Layer 4 Microarchitectural Roofline / Cache-Line ABI & Hot-Path SIMD/MCA gates (check-helix-roofline.py, check-helix-mca.sh)
  4c. Layer 6 GenMC RC11/ARMv8 DPOR weak-memory verification on lock-free C11 microkernels (check-helix-genmc.sh)
  4d. Zero-Drift Direct-C & Mixed-Size Gates (check-helix-thread-safety.sh, check-helix-cbmc.sh, check-helix-herd7.sh, check-helix-libfuzzer.sh)
  5. Apalache 0.63.0 Snowcat typecheck + symbolic model check:
     - HelixConcurrentGC.tla (qualitative concurrency safety)
     - HelixWorkSpan.tla (quantitative Min-Time-Advance virtual-clock makespan skew)
     - HelixPinRescue.tla (pin-aware Full STW sweep, recycled gaps & anti-thrashing)
     - HelixDeltaDemotion.tla (Phase 4 double-buffered delta-to-RSet demotion & 3-state cards)

Environment overrides:
  LEAN_BIN           Path to Lean 4 binary
  APALACHE_BIN       Path to apalache-mc binary
  APALACHE_LENGTH    Bounded model-check trace length for safety spec (default: 16, --quick: 10)
  WORKSPAN_LENGTH    Bounded model-check trace length for Work-Span spec (default: 16, --quick: 10)
  REQUIRE_ALL_FORMAL Set to 1 to fail-closed if ANY optional Layer-6/7 verifier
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

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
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
WS_PY_GATE="$ROOT/scripts/check-helix-workspan.py"
PACING_PY_GATE="$ROOT/scripts/check-helix-pacing.py"
ROOFLINE_PY_GATE="$ROOT/scripts/check-helix-roofline.py"
MCA_SH_GATE="$ROOT/scripts/check-helix-mca.sh"
GENMC_SH_GATE="$ROOT/scripts/check-helix-genmc.sh"
TSA_SH_GATE="$ROOT/scripts/check-helix-thread-safety.sh"
CBMC_SH_GATE="$ROOT/scripts/check-helix-cbmc.sh"
HERD7_SH_GATE="$ROOT/scripts/check-helix-herd7.sh"
LIBFUZZER_SH_GATE="$ROOT/scripts/check-helix-libfuzzer.sh"

# Fail-closed formal mode: setting REQUIRE_ALL_FORMAL=1 prevents silent skips
# across ALL Layer-6/7 external verifiers (GenMC, Clang TSA, CBMC, herd7,
# libFuzzer) and auto-adds opam's bin directory for herd7 when installed.
REQUIRE_ALL_FORMAL="${REQUIRE_ALL_FORMAL:-0}"
case "$REQUIRE_ALL_FORMAL" in
  0|1) ;;
  *) echo "ERROR: REQUIRE_ALL_FORMAL must be 0 or 1, got '$REQUIRE_ALL_FORMAL'." >&2; exit 2 ;;
esac
if [[ -d "$HOME/.opam/default/bin" ]]; then
  export PATH="$PATH:$HOME/.opam/default/bin"
fi
if [[ "$REQUIRE_ALL_FORMAL" == "1" ]]; then
  export REQUIRE_GENMC=1
  export REQUIRE_CBMC=1
  export REQUIRE_HERD7=1
  export REQUIRE_LIBFUZZER=1
fi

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

echo "=== [1/5] Lean 4 Unbounded Safety Proof (HelixConcurrentGC.lean) ==="
"$LEAN_BIN" --version
"$LEAN_BIN" "$LEAN_SPEC"

# Kernel axiom audit: reject sorryAx or any custom/unsound axiom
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
  echo "ERROR: Unexpected or unsound axiom detected in HelixConcurrentGC.lean!" >&2
  exit 1
fi
echo "Lean 4 safety proof PASSED (zero sorry, constructive Core/Std axioms only)."

echo "=== [2/5] Lean 4 Unbounded Work-Span Brent Proof (HelixWorkSpan.lean) ==="
"$LEAN_BIN" "$WS_LEAN_SPEC"

WS_AXIOM_OUT="$(
  cat "$WS_LEAN_SPEC" - <<'EOF' | "$LEAN_BIN" --stdin
#print axioms HelixWorkSpan.brent_makespan_bound
#print axioms HelixWorkSpan.over_decomposition_efficiency
#print axioms HelixWorkSpan.twoGear_span_bounded
#print axioms HelixWorkSpan.twoGear_zero_empty_dram_reads
#print axioms HelixWorkSpan.twoGear_fast_skip_reaches_region_end
#print axioms HelixWorkSpan.twoGear_strict_progress
#print axioms HelixWorkSpan.helix_twoGear_brent_guarantee
#print axioms HelixWorkSpan.old_single_gear_12gb_skew_counterexample
#print axioms HelixWorkSpan.helix_twoGear_12gb_over_decomposed
EOF
)"
echo "$WS_AXIOM_OUT"
if echo "$WS_AXIOM_OUT" | grep -Eq 'sorryAx|Classical\.choice|Lean\.ofReduceBool|Lean\.trustCompiler'; then
  echo "ERROR: Unexpected or unsound axiom detected in HelixWorkSpan.lean!" >&2
  exit 1
fi
echo "Lean 4 Work-Span Brent proof PASSED (zero sorry, constructive Core/Std axioms only)."

echo "=== [2b/5] Lean 4 Unbounded Pin-Rescue & Recycled-Gap Proof (HelixPinRescue.lean) ==="
"$LEAN_BIN" "$PIN_LEAN_SPEC"

PIN_AXIOM_OUT="$(
  cat "$PIN_LEAN_SPEC" - <<'EOF' | "$LEAN_BIN" --stdin
#print axioms HelixPinRescue.lockWord_storeState_preserves_hash
#print axioms HelixPinRescue.lockWord_storeState_sets_state
#print axioms HelixPinRescue.lockWord_installHash_preserves_state
#print axioms HelixPinRescue.lockWord_installHash_sets_hash
#print axioms HelixPinRescue.aligned_gap_strictly_disjoint
#print axioms HelixPinRescue.tail_gap_strictly_disjoint
#print axioms HelixPinRescue.tams_guard_protects_compact_targets
#print axioms HelixPinRescue.moved_holder_discovered_via_allocBitmap
#print axioms HelixPinRescue.intraCard_granuleStep_finds_survivor
#print axioms HelixPinRescue.pin_rescue_reachable_safe
#print axioms HelixPinRescue.gap_progress_conservation
#print axioms HelixPinRescue.amortized_gaps_consumed_before_proactive_gc
#print axioms HelixPinRescue.pin_rescue_full_cycle_witness
EOF
)"
echo "$PIN_AXIOM_OUT"
if echo "$PIN_AXIOM_OUT" | grep -Eq 'sorryAx|Classical\.choice|Lean\.ofReduceBool|Lean\.trustCompiler'; then
  echo "ERROR: Unexpected or unsound axiom detected in HelixPinRescue.lean!" >&2
  exit 1
fi
echo "Lean 4 Pin-Rescue proof PASSED (zero sorry, constructive Core/Std axioms only)."

echo "=== [2c/5] Lean 4 Unbounded Phase-4 Delta-to-RSet Demotion Proof (HelixDeltaDemotion.lean) ==="
"$LEAN_BIN" "$DELTA_LEAN_SPEC"

DELTA_AXIOM_OUT="$(
  cat "$DELTA_LEAN_SPEC" - <<'EOF' | "$LEAN_BIN" --stdin
#print axioms HelixDeltaDemotion.casDemote_preserves_dirty_order1
#print axioms HelixDeltaDemotion.casDemote_preserves_dirty_order2
#print axioms HelixDeltaDemotion.casDemote_quiet_youngOnly
#print axioms HelixDeltaDemotion.delta_demotion_reachable_safe
#print axioms HelixDeltaDemotion.delta_demotion_full_witness
#print axioms HelixDeltaDemotion.delta_demotion_nonpinned_preempt_ygc_witness
#print axioms HelixDeltaDemotion.delta_demotion_young_promo_witness
#print axioms HelixDeltaDemotion.broken_young_promo_without_oldDelta_violates_inv1
EOF
)"
echo "$DELTA_AXIOM_OUT"
if echo "$DELTA_AXIOM_OUT" | grep -Eq 'sorryAx|Classical\.choice|Lean\.ofReduceBool|Lean\.trustCompiler'; then
  echo "ERROR: Unexpected or unsound axiom detected in HelixDeltaDemotion.lean!" >&2
  exit 1
fi
echo "Lean 4 Delta-to-RSet Demotion proof PASSED (zero sorry, constructive Core/Std axioms only)."

if [[ "$MODE" == "lean-only" ]]; then
  exit 0
fi

FORMAL_PY="$ROOT/target/Debug/formal-tools/z3-venv/bin/python"
if [[ ! -x "$FORMAL_PY" ]]; then
  FORMAL_PY="python3"
fi

echo "=== [3/5] Z3 SMT Adversarial Topology & 5-Topology Simulator ==="
"$FORMAL_PY" "$WS_PY_GATE"

echo "=== [4/5] Layer 5 Pacing & Grouping DES + Hypothesis Fuzzer ==="
if [[ "$MODE" == "quick" ]]; then
  "$FORMAL_PY" "$PACING_PY_GATE" --quick
else
  "$FORMAL_PY" "$PACING_PY_GATE"
fi

echo "=== [4b/5] Microarchitecture Roofline, Cache-Line ABI & Hot-Path SIMD/MCA Gates ==="
"$FORMAL_PY" "$ROOFLINE_PY_GATE"
PYTHON="$FORMAL_PY" "$MCA_SH_GATE"

echo "=== [4c/5] Layer 6 GenMC RC11/ARMv8 DPOR Weak-Memory Gate ==="
GENMC_RAN=0
if [[ -n "${GENMC_BIN:-}" && -x "${GENMC_BIN:-}" ]] || command -v genmc >/dev/null 2>&1 || \
   (command -v docker >/dev/null 2>&1 && docker image inspect "${GENMC_DOCKER_IMAGE:-genmc/genmc:latest}" >/dev/null 2>&1); then
  GENMC_RAN=1
fi
if [[ "$MODE" == "quick" ]]; then
  GENMC_MODELS="${GENMC_MODELS:-rc11}" "$GENMC_SH_GATE"
else
  GENMC_MODELS="${GENMC_MODELS:-rc11 arm8}" "$GENMC_SH_GATE"
fi

echo "=== [4d/5] Zero-Drift Compile-Time TSA, CBMC, Mixed-Size herd7 & libFuzzer Gates ==="
if command -v clang >/dev/null 2>&1; then
  "$TSA_SH_GATE"
elif [[ "$REQUIRE_ALL_FORMAL" == "1" ]]; then
  echo "ERROR: clang not found for -Wthread-safety gate (REQUIRE_ALL_FORMAL=1)." >&2
  exit 1
fi
"$CBMC_SH_GATE"
"$HERD7_SH_GATE"
if [[ "$MODE" == "quick" ]]; then
  FUZZ_RUNS="${FUZZ_RUNS:-200}" "$LIBFUZZER_SH_GATE"
else
  FUZZ_RUNS="${FUZZ_RUNS:-400}" "$LIBFUZZER_SH_GATE"
  FUZZ_RUNS="${FUZZ_RUNS:-400}" "$LIBFUZZER_SH_GATE" --compressed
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

echo "=== [5a/5] Apalache Symbolic Safety Check (Java $JAVA_MAJOR, length=$APALACHE_LENGTH) ==="
"$APALACHE_BIN" version
"$APALACHE_BIN" typecheck --out-dir="$RUN_DIR/typecheck" "$TLA_SPEC"
"$APALACHE_BIN" check \
  --out-dir="$RUN_DIR/check" \
  --config="$TLA_CFG" \
  --smt-encoding=arrays \
  --length="$APALACHE_LENGTH" \
  "$TLA_SPEC"

if [[ "$MODE" == "quick" ]]; then
  echo "=== [5b/5] Apalache Deep Randomized Simulation (length=24, max-run=40) ==="
  "$APALACHE_BIN" simulate \
    --out-dir="$RUN_DIR/simulate" \
    --config="$TLA_CFG" \
    --smt-encoding=arrays \
    --length=24 \
    --max-run=40 \
    "$TLA_SPEC"
fi

echo "=== [5c/5] Apalache Quantitative Min-Time-Advance Work-Span Check (length=$WORKSPAN_LENGTH) ==="
"$APALACHE_BIN" typecheck --out-dir="$RUN_DIR/ws-typecheck" "$WS_TLA_SPEC"
"$APALACHE_BIN" check \
  --out-dir="$RUN_DIR/ws-check" \
  --config="$WS_TLA_CFG" \
  --smt-encoding=arrays \
  --length="$WORKSPAN_LENGTH" \
  "$WS_TLA_SPEC"

echo "=== [5d/5] Apalache Symbolic Pin-Rescue & Recycled-Gap Check (length=$APALACHE_LENGTH) ==="
"$APALACHE_BIN" typecheck --out-dir="$RUN_DIR/pin-typecheck" "$PIN_TLA_SPEC"
"$APALACHE_BIN" check \
  --out-dir="$RUN_DIR/pin-check" \
  --config="$PIN_TLA_CFG" \
  --smt-encoding=arrays \
  --length="$APALACHE_LENGTH" \
  "$PIN_TLA_SPEC"

if [[ "$MODE" == "quick" ]]; then
  echo "=== [5e/5] Apalache Randomized Pin-Rescue Simulation (length=20, max-run=30) ==="
  "$APALACHE_BIN" simulate \
    --out-dir="$RUN_DIR/pin-simulate" \
    --config="$PIN_TLA_CFG" \
    --smt-encoding=arrays \
    --length=20 \
    --max-run=30 \
    "$PIN_TLA_SPEC"
fi

echo "=== [5f/5] Apalache Symbolic Phase-4 Delta-to-RSet Demotion Check (length=$APALACHE_LENGTH) ==="
"$APALACHE_BIN" typecheck --out-dir="$RUN_DIR/delta-typecheck" "$DELTA_TLA_SPEC"
"$APALACHE_BIN" check \
  --out-dir="$RUN_DIR/delta-check" \
  --config="$DELTA_TLA_CFG" \
  --smt-encoding=arrays \
  --length="$APALACHE_LENGTH" \
  "$DELTA_TLA_SPEC"

if [[ "$MODE" == "quick" ]]; then
  echo "=== [5g/5] Apalache Randomized Phase-4 Delta-to-RSet Simulation (length=20, max-run=30) ==="
  "$APALACHE_BIN" simulate \
    --out-dir="$RUN_DIR/delta-simulate" \
    --config="$DELTA_TLA_CFG" \
    --smt-encoding=arrays \
    --length=20 \
    --max-run=30 \
    "$DELTA_TLA_SPEC"
fi

if [[ "$GENMC_RAN" -eq 1 ]]; then
  echo "ALL HELIX GC 6-LAYER FORMAL SAFETY, QUANTITATIVE & WEAK-MEMORY CHECKS PASSED."
else
  echo "HELIX GC LAYERS 1-5 PASSED (Layer 6 GenMC skipped — install genmc or 'docker pull genmc/genmc', or pass REQUIRE_GENMC=1 to fail-closed)."
fi

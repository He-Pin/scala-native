#!/usr/bin/env bash
set -euo pipefail

# =============================================================================
# Helix GC Mixed-Size ARMv8 Weak-Memory Gate (`herd7`)
# =============================================================================
# Complements GenMC (same-size atomic accesses) by verifying Helix's mixed-size
# card-table contract (1-byte mutator `STRB` dirty mark vs 8-byte SWAR / 16-byte
# NEON wide card scans) under ARMv8 mixed-size axiomatic semantics (`herd7`).
#
#   - Gate A (Negative Self-Test): `*_broken.litmus` MUST report `Sometimes`
#   - Gate B (Production Litmus):  `*_ok.litmus` MUST report `Never`

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
HERD_DIR="$ROOT/nativelib/src/test/formal/helix/herd7"
REQUIRE_HERD7="${REQUIRE_HERD7:-0}"
HERD7_BIN="${HERD7_BIN:-$(command -v herd7 2>/dev/null || true)}"
if [[ -z "$HERD7_BIN" && -x "$HOME/.opam/default/bin/herd7" ]]; then
  HERD7_BIN="$HOME/.opam/default/bin/herd7"
fi

if [[ -z "$HERD7_BIN" || ! -x "$HERD7_BIN" ]]; then
  if [[ "$REQUIRE_HERD7" == "1" ]]; then
    echo "ERROR: herd7 not found (install via 'opam install herdtools7' or set HERD7_BIN)." >&2
    exit 1
  fi
  echo "=== [herd7 Mixed-Size Gate] Optional — Not Installed (skip; set REQUIRE_HERD7=1 to fail-closed) ==="
  exit 0
fi

echo "=== [herd7 Mixed-Size ARMv8 Gate] $("$HERD7_BIN" -version 2>&1 | head -n 1) ==="
neg_count=0
for f in "$HERD_DIR"/*_broken.litmus; do
  [[ -e "$f" ]] || continue
  neg_count=$((neg_count + 1))
  set +e
  out="$("$HERD7_BIN" -variant mixed "$f" 2>&1)"
  rc=$?
  set -e
  if [[ "$rc" -ne 0 ]] || ! printf '%s\n' "$out" | grep -qE "Observation .* (Sometimes|Always)"; then
    echo "FAIL [herd7 Gate A]: $(basename "$f") did not observe 'Sometimes' (rc=$rc)!" >&2
    echo "$out" >&2
    exit 1
  fi
  echo "  [Gate A Self-Test PASS] $(basename "$f") -> Sometimes (reordering detected)"
done
if [[ "$neg_count" -eq 0 ]]; then
  echo "FAIL [herd7 Gate A]: no *_broken.litmus files found in $HERD_DIR!" >&2
  exit 1
fi

pos_count=0
for f in "$HERD_DIR"/*_ok.litmus; do
  [[ -e "$f" ]] || continue
  pos_count=$((pos_count + 1))
  set +e
  out="$("$HERD7_BIN" -variant mixed "$f" 2>&1)"
  rc=$?
  set -e
  if [[ "$rc" -ne 0 ]] || ! printf '%s\n' "$out" | grep -q "Observation .* Never"; then
    echo "FAIL [herd7 Gate B]: $(basename "$f") was NOT 'Never' (rc=$rc)!" >&2
    echo "$out" >&2
    exit 1
  fi
  echo "  [Gate B PASS] $(basename "$f") -> Never (0 violations)"
done
if [[ "$pos_count" -eq 0 ]]; then
  echo "FAIL [herd7 Gate B]: no *_ok.litmus files found in $HERD_DIR!" >&2
  exit 1
fi
echo "ALL HELIX GC MIXED-SIZE HERD7 GATES PASSED ($neg_count negative, $pos_count positive)."

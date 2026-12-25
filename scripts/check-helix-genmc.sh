#!/usr/bin/env bash
set -euo pipefail

# Helix GC Layer 6 Formal Verification Gate: GenMC RC11 & ARMv8 DPOR Checker
#
# Exhaustively verifies Helix GC's 22 lock-free C11 weak-memory microkernels
# under RC11 and ARMv8 Dynamic Partial Order Reduction (DPOR), checking BOTH:
#   - Gate A (Negative Self-Test): `-DHELIX_GENMC_BROKEN_MODEL=1` MUST be
#     rejected by GenMC with a concrete safety/race/assertion failure (never a
#     docker or compilation error), proving every microkernel is non-vacuous.
#   - Gate B (Production Weak-Memory Proofs): Exact production C11 memory
#     orders MUST pass with 0 errors and > 0 complete executions explored (no
#     default `--unroll` cap, avoiding silent loop truncation).
#
# Execution backend (auto-detected):
#   1. Native `genmc` binary (`GENMC_BIN` or on `PATH`), OR
#   2. Official Docker image `genmc/genmc` (`GENMC_DOCKER_IMAGE`, default
#      `genmc/genmc:latest`).

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
GENMC_DIR="$ROOT/nativelib/src/test/formal/helix/genmc"
GENMC_TMP_DIR="$ROOT/target/Debug/formal-runs/genmc"
GENMC_DOCKER_IMAGE="${GENMC_DOCKER_IMAGE:-genmc/genmc:latest}"
if [[ -n "${GENMC_MODEL:-}" ]]; then
  GENMC_MODELS="${GENMC_MODEL}"
else
  GENMC_MODELS="${GENMC_MODELS:-rc11 arm8}"
fi
# Omit `--unroll` by default so GenMC's spin-assume verifies unbounded loops
# without risk of silent loop-unroll truncation (optional override via env).
UNROLL_LIMIT="${GENMC_UNROLL:-}"
REQUIRE_GENMC="${REQUIRE_GENMC:-${REQUIRE_ALL_FORMAL:-0}}"
case "$REQUIRE_GENMC" in
  0|1) ;;
  *) echo "ERROR: REQUIRE_GENMC/REQUIRE_ALL_FORMAL must be 0 or 1, got '$REQUIRE_GENMC'." >&2; exit 2 ;;
esac

KERNELS=(
  "span_queue_dpor.c"
  "two_gear_cursor_dpor.c"
  "bitmap_materialize_dpor.c"
  "futex_sync_dpor.c"
  "evac_abort_dpor.c"
  "delta_demotion_dpor.c"
  "chasing_mode_dpor.c"
  "emergency_reserve_dpor.c"
  "membarrier_handshake_dpor.c"
  "satb_young_corun_dpor.c"
  "forkjoin_split_dpor.c"
  "chase_lev_chunk_dpor.c"
  "assist_gate_dpor.c"
  "stw_two_cycle_wake_dpor.c"
  "lvb_slot_selfheal_dpor.c"
  "active_pool_tlab_dpor.c"
  "vt_handle_dirty_dpor.c"
  "worker_spin_park_dpor.c"
  "span_ring_spmc_dpor.c"
  "termination_rendezvous_dpor.c"
  "caffeine_mpsc_drain_dpor.c"
  "workqueue_mpsc_dpor.c"
)

# Resolve GenMC runner backend (native binary or Docker image).
BACKEND=""
DOCKER_PLATFORM_ARGS=()
GENMC_BIN="${GENMC_BIN:-$(command -v genmc 2>/dev/null || true)}"
if [[ -n "$GENMC_BIN" && -x "$GENMC_BIN" ]]; then
  BACKEND="native"
elif command -v docker >/dev/null 2>&1 && docker image inspect "$GENMC_DOCKER_IMAGE" >/dev/null 2>&1; then
  BACKEND="docker"
  IMG_ARCH="$(docker image inspect --format '{{.Architecture}}' "$GENMC_DOCKER_IMAGE" 2>/dev/null || true)"
  if [[ "$IMG_ARCH" == "amd64" ]]; then
    DOCKER_PLATFORM_ARGS=(--platform linux/amd64)
  fi
fi

if [[ -z "$BACKEND" ]]; then
  if [[ "$REQUIRE_GENMC" == "1" ]]; then
    echo "ERROR: GenMC not found (neither native 'genmc' nor Docker image '$GENMC_DOCKER_IMAGE')." >&2
    exit 1
  fi
  echo "=== [Layer 6] GenMC RC11/ARMv8 DPOR Gate (Optional — Not Installed) ==="
  echo "  [INFO] Install native 'genmc' or run 'docker pull genmc/genmc' (or set REQUIRE_GENMC=1 to fail-closed)."
  exit 0
fi

run_genmc() {
  local model="$1"
  local kernel_file="$2"
  shift 2
  local extra_genmc_flags=()
  while [[ $# -gt 0 && "$1" != "--" ]]; do
    extra_genmc_flags+=("$1")
    shift
  done
  if [[ $# -gt 0 && "$1" == "--" ]]; then
    shift
  fi
  local extra_cflags=("$@")
  local flags=(
    "--${model}"
    "--disable-estimation"
  )
  if [[ -n "$UNROLL_LIMIT" ]]; then
    flags+=("--unroll=${UNROLL_LIMIT}")
  fi
  if [[ ${#extra_genmc_flags[@]} -gt 0 ]]; then
    flags+=("${extra_genmc_flags[@]}")
  fi
  flags+=("--" "-std=c11")
  if [[ ${#extra_cflags[@]} -gt 0 ]]; then
    flags+=("${extra_cflags[@]}")
  fi
  if [[ "$BACKEND" == "native" ]]; then
    mkdir -p "$GENMC_TMP_DIR"
    flags+=(
      "-I$ROOT/nativelib/src/main/resources/scala-native"
      "-I$ROOT/nativelib/src/main/resources/scala-native/gc"
      "-I$ROOT/nativelib/src/main/resources/scala-native/gc/helix"
    )
    TMPDIR="$GENMC_TMP_DIR" "$GENMC_BIN" "${flags[@]}" "$GENMC_DIR/$kernel_file"
  else
    flags+=(
      "-I/sn"
      "-I/sn/gc"
      "-I/sn/gc/helix"
    )
    docker run --rm ${DOCKER_PLATFORM_ARGS[@]+"${DOCKER_PLATFORM_ARGS[@]}"} \
      -v "$GENMC_DIR:/work:ro" \
      -v "$ROOT/nativelib/src/main/resources/scala-native:/sn:ro" \
      "$GENMC_DOCKER_IMAGE" \
      genmc "${flags[@]}" "/work/$kernel_file"
  fi
}

echo "=== [Layer 6] GenMC DPOR Weak-Memory Gate (backend=${BACKEND}, models=${GENMC_MODELS}) ==="
if [[ "$BACKEND" == "native" ]]; then
  "$GENMC_BIN" --version | sed 's/^/  /'
else
  docker run --rm ${DOCKER_PLATFORM_ARGS[@]+"${DOCKER_PLATFORM_ARGS[@]}"} \
    "$GENMC_DOCKER_IMAGE" genmc --version | sed 's/^/  /'
fi

for model in $GENMC_MODELS; do
  model_upper="$(printf '%s' "$model" | tr '[:lower:]' '[:upper:]')"
  echo ""
  echo "=== [GenMC/${model_upper} Gate A] Negative Self-Tests (-DHELIX_GENMC_BROKEN_MODEL=1 MUST FAIL) ==="
  for k in "${KERNELS[@]}"; do
    set +e
    out="$(run_genmc "$model" "$k" -- -DHELIX_GENMC_BROKEN_MODEL=1 2>&1)"
    rc=$?
    set -e
    if [[ "$rc" -eq 0 ]]; then
      echo "FAIL [Self-Test/${model_upper}]: $k with BROKEN_MODEL unexpectedly PASSED!" >&2
      echo "$out" >&2
      exit 1
    fi
    err_line="$(printf '%s\n' "$out" | grep -m1 -E "Error: Safety violation!|Error: Non-atomic race!|Error: Deadlock!|Error: Liveness|Assertion violation:" || true)"
    if [[ -z "$err_line" ]]; then
      echo "FAIL [Self-Test/${model_upper}]: $k failed without a recognized GenMC safety/race error (rc=$rc; check compiler/docker error)!" >&2
      echo "$out" >&2
      exit 1
    fi
    echo "  [Self-Test PASS] $k -> rejected broken model ($err_line)"
  done

  # Independent Gate A self-test for delta_demotion_dpor.c LVB-only omission:
  # keeps CAS(0->2) & youngVisitSlot intact and omits ONLY mutator LVB's
  # `oldDeltaCardsPromo = DIRTY`, proving GenMC catches the LVB-win race
  # independently under both RC11 and ARMv8.
  set +e
  promo_out="$(run_genmc "$model" "delta_demotion_dpor.c" -- -DHELIX_GENMC_BROKEN_PROMO_MODEL=1 2>&1)"
  promo_rc=$?
  set -e
  if [[ "$promo_rc" -eq 0 ]]; then
    echo "FAIL [Self-Test/${model_upper}]: delta_demotion_dpor.c with BROKEN_PROMO_MODEL unexpectedly PASSED!" >&2
    echo "$promo_out" >&2
    exit 1
  fi
  promo_err="$(printf '%s\n' "$promo_out" | grep -m1 -E "Error: Safety violation!|Error: Non-atomic race!|Error: Deadlock!|Error: Liveness|Assertion violation:" || true)"
  if [[ -z "$promo_err" ]]; then
    echo "FAIL [Self-Test/${model_upper}]: delta_demotion_dpor.c (BROKEN_PROMO_MODEL) failed without a recognized GenMC safety/race error (rc=$promo_rc)!" >&2
    echo "$promo_out" >&2
    exit 1
  fi
  echo "  [Self-Test PASS] delta_demotion_dpor.c (LVB promo-only) -> rejected broken model ($promo_err)"

  # Independent Gate A self-test for chasing_mode_dpor.c unlocked LeaveChasingMode
  # race: keeps the fixed exit condition intact and removes workerLock +
  # stalledMutators==0 re-check, proving GenMC catches premature clearing.
  # `--disable-ipr --disable-sr` is passed ONLY for this broken self-test because
  # GenMC's IPR/SR otherwise aborts early on `Warning: Unordered writes!` for
  # the intentionally unlocked write to `chasingMode` before reaching the
  # live-chasing `Safety violation!` assertion; Gate B runs default flags.
  set +e
  chase_out="$(run_genmc "$model" "chasing_mode_dpor.c" --disable-ipr --disable-sr -- -DHELIX_GENMC_BROKEN_RACE_MODEL=1 2>&1)"
  chase_rc=$?
  set -e
  if [[ "$chase_rc" -eq 0 ]]; then
    echo "FAIL [Self-Test/${model_upper}]: chasing_mode_dpor.c with BROKEN_RACE_MODEL unexpectedly PASSED!" >&2
    echo "$chase_out" >&2
    exit 1
  fi
  chase_err="$(printf '%s\n' "$chase_out" | grep -m1 -E "Error: Safety violation!|Error: Non-atomic race!|Error: Deadlock!|Error: Liveness|Assertion violation:" || true)"
  if [[ -z "$chase_err" ]]; then
    echo "FAIL [Self-Test/${model_upper}]: chasing_mode_dpor.c (BROKEN_RACE_MODEL) failed without a recognized GenMC safety/race error (rc=$chase_rc)!" >&2
    echo "$chase_out" >&2
    exit 1
  fi
  echo "  [Self-Test PASS] chasing_mode_dpor.c (unlocked LeaveChasingMode race) -> rejected broken model ($chase_err)"

  # Independent Gate A self-test for membarrier_handshake_dpor.c IsAtSafepoint
  # read-order bug: keeps asymmetric membarrier intact and reads `state` before
  # `stackTop`, proving GenMC catches stale pre-Admit UNMANAGED pairing with
  # post-Managed `stackTop` before `SwitchState(Unmanaged)` stores `state`.
  set +e
  mb_order_out="$(run_genmc "$model" "membarrier_handshake_dpor.c" -- -DHELIX_GENMC_BROKEN_ORDER_MODEL=1 2>&1)"
  mb_order_rc=$?
  set -e
  if [[ "$mb_order_rc" -eq 0 ]]; then
    echo "FAIL [Self-Test/${model_upper}]: membarrier_handshake_dpor.c with BROKEN_ORDER_MODEL unexpectedly PASSED!" >&2
    echo "$mb_order_out" >&2
    exit 1
  fi
  mb_order_err="$(printf '%s\n' "$mb_order_out" | grep -m1 -E "Error: Safety violation!|Error: Non-atomic race!|Error: Deadlock!|Error: Liveness|Assertion violation:" || true)"
  if [[ -z "$mb_order_err" ]]; then
    echo "FAIL [Self-Test/${model_upper}]: membarrier_handshake_dpor.c (BROKEN_ORDER_MODEL) failed without a recognized GenMC safety/race error (rc=$mb_order_rc)!" >&2
    echo "$mb_order_out" >&2
    exit 1
  fi
  echo "  [Self-Test PASS] membarrier_handshake_dpor.c (IsAtSafepoint state-before-stackTop order) -> rejected broken model ($mb_order_err)"

  # Independent Gate A self-tests for satb_young_corun_dpor.c (Bug B pinned-Young
  # omission, Path A pre-ResolveForwarded omission, and Bug C mid-mark forwarding
  # omission; Bug A dying-CSet SATB bridge omission is already tested by default
  # BROKEN_MODEL above).
  for extra_macro in HELIX_GENMC_BROKEN_PIN_MODEL HELIX_GENMC_BROKEN_PREFWD_MODEL HELIX_GENMC_BROKEN_MIDFWD_MODEL; do
    set +e
    satb_out="$(run_genmc "$model" "satb_young_corun_dpor.c" -- "-D${extra_macro}=1" 2>&1)"
    satb_rc=$?
    set -e
    if [[ "$satb_rc" -eq 0 ]]; then
      echo "FAIL [Self-Test/${model_upper}]: satb_young_corun_dpor.c with ${extra_macro} unexpectedly PASSED!" >&2
      echo "$satb_out" >&2
      exit 1
    fi
    satb_err="$(printf '%s\n' "$satb_out" | grep -m1 -E "Error: Safety violation!|Error: Non-atomic race!|Assertion violation:" || true)"
    if [[ -z "$satb_err" ]]; then
      echo "FAIL [Self-Test/${model_upper}]: satb_young_corun_dpor.c (${extra_macro}) failed without a recognized GenMC safety/race error (rc=$satb_rc)!" >&2
      echo "$satb_out" >&2
      exit 1
    fi
    echo "  [Self-Test PASS] satb_young_corun_dpor.c (${extra_macro}) -> rejected broken model ($satb_err)"
  done

  # Under C11 RC11, also prove that weakening assist_gate_dpor.c from `seq_cst`
  # to pure `release`/`acquire`/`acq_rel` violates Store Buffering (ARMv8
  # hardware `stlr -> ldar` enforces RCsc, so RC11 is the canonical C11 proof).
  if [[ "$model" == "rc11" ]]; then
    set +e
    acqrel_out="$(run_genmc "$model" "assist_gate_dpor.c" -- -DHELIX_GENMC_BROKEN_ACQREL_MODEL=1 2>&1)"
    acqrel_rc=$?
    set -e
    if [[ "$acqrel_rc" -eq 0 ]]; then
      echo "FAIL [Self-Test/${model_upper}]: assist_gate_dpor.c with BROKEN_ACQREL_MODEL unexpectedly PASSED!" >&2
      echo "$acqrel_out" >&2
      exit 1
    fi
    acqrel_err="$(printf '%s\n' "$acqrel_out" | grep -m1 -E "Error: Safety violation!|Error: Non-atomic race!|Assertion violation:" || true)"
    if [[ -z "$acqrel_err" ]]; then
      echo "FAIL [Self-Test/${model_upper}]: assist_gate_dpor.c (BROKEN_ACQREL_MODEL) failed without a recognized GenMC safety/race error (rc=$acqrel_rc)!" >&2
      echo "$acqrel_out" >&2
      exit 1
    fi
    echo "  [Self-Test PASS] assist_gate_dpor.c (RC11 release/acquire SB) -> rejected broken model ($acqrel_err)"
  fi

  # Independent Gate A self-test for termination_rendezvous_dpor.c: weakens
  # `workingWorkers` from `acq_rel`/`acquire` to `relaxed` (keeping the
  # rendezvous loop intact), proving GenMC catches missing cross-worker mark
  # visibility upon seeing `workingWorkers == 0` under BOTH RC11 and ARMv8.
  set +e
  term_out="$(run_genmc "$model" "termination_rendezvous_dpor.c" -- -DHELIX_GENMC_BROKEN_RELAXED_MODEL=1 2>&1)"
  term_rc=$?
  set -e
  if [[ "$term_rc" -eq 0 ]]; then
    echo "FAIL [Self-Test/${model_upper}]: termination_rendezvous_dpor.c with BROKEN_RELAXED_MODEL unexpectedly PASSED!" >&2
    echo "$term_out" >&2
    exit 1
  fi
  term_err="$(printf '%s\n' "$term_out" | grep -m1 -E "Error: Safety violation!|Error: Non-atomic race!|Error: Deadlock!|Error: Liveness|Assertion violation:" || true)"
  if [[ -z "$term_err" ]]; then
    echo "FAIL [Self-Test/${model_upper}]: termination_rendezvous_dpor.c (BROKEN_RELAXED_MODEL) failed without a recognized GenMC safety/race error (rc=$term_rc)!" >&2
    echo "$term_out" >&2
    exit 1
  fi
  echo "  [Self-Test PASS] termination_rendezvous_dpor.c (relaxed workingWorkers) -> rejected broken model ($term_err)"

  echo ""
  echo "=== [GenMC/${model_upper} Gate B] Production Helix C11 Exhaustive Verification ==="
  for k in "${KERNELS[@]}"; do
    set +e
    out="$(run_genmc "$model" "$k" 2>&1)"
    rc=$?
    set -e
    if [[ "$rc" -ne 0 ]] || ! printf '%s\n' "$out" | grep -q "No errors were detected"; then
      echo "FAIL [Gate B/${model_upper}]: $k failed under GenMC --${model} (rc=$rc)!" >&2
      echo "$out" >&2
      exit 1
    fi
    exec_count="$(printf '%s\n' "$out" | sed -nE 's/^Number of complete executions explored:[[:space:]]*([0-9]+).*/\1/p' | head -n 1)"
    if [[ -z "$exec_count" || "$exec_count" -le 0 ]]; then
      echo "FAIL [Gate B/${model_upper}]: $k explored 0 complete executions (vacuous pass)!" >&2
      echo "$out" >&2
      exit 1
    fi
    if printf '%s\n' "$out" | grep -q "Warning: Unordered writes!"; then
      # Strictly allowlisted intentional concurrent write-vs-CAS races:
      # 1. `delta_demotion_dpor.c` on `activeCardTable[0]` (2-inst write barrier
      #    vs 3-state card `CAS(0 -> 2)`).
      # 2. `lvb_slot_selfheal_dpor.c` on `heapSlot` (mutator field store vs
      #    LVB/worker `CAS(OLD -> COPY)` self-heal).
      # Parse EVERY `Warning: Unordered writes!` block and verify BOTH
      # conflicting events target strictly the allowlisted variable, rejecting
      # any warning on any other variable or kernel.
      allow_var=""
      allow_coh=""
      if [[ "$k" == "delta_demotion_dpor.c" ]]; then
        allow_var="(activeCardTable[0],"
        allow_coh="activeCardTable[0]:"
      elif [[ "$k" == "lvb_slot_selfheal_dpor.c" ]]; then
        allow_var="(heapSlot[0],"
        allow_coh="heapSlot[0]:"
      fi
      if [[ -z "$allow_var" ]] || ! printf '%s\n' "$out" | awk -v allow_var="$allow_var" -v allow_coh="$allow_coh" '
        BEGIN { in_warn = 0; in_coh = 0; bad = 0; seen = 0; ev1 = ""; ev2 = ""; ok1 = 0; ok2 = 0 }
        function finish_block() {
          if (in_warn) {
            if (ev1 == "" || ev2 == "" || !ok1 || !ok2) bad = 1
            in_warn = 0; in_coh = 0; ev1 = ""; ev2 = ""; ok1 = 0; ok2 = 0
          }
        }
        /Warning: Unordered writes!/ {
          finish_block()
          in_warn = 1; in_coh = 0; seen++
          next
        }
        in_warn && /^Event \([0-9]+, [0-9]+\) conflicts with event \([0-9]+, [0-9]+\) in graph:/ {
          if (ev1 != "") {
            if (!ok1 || !ok2) bad = 1
          }
          ok1 = 0; ok2 = 0; in_coh = 0
          line = $0
          sub(/^Event /, "", line)
          ev1 = line
          sub(/ conflicts with event .*/, "", ev1)
          ev2 = line
          sub(/.* conflicts with event /, "", ev2)
          sub(/ in graph:.*/, "", ev2)
          next
        }
        in_warn && /^Coherence:/ {
          in_coh = 1
          next
        }
        in_warn && in_coh {
          if ($0 == "" || /^Unordered writes/ || /^\*\*\*/) {
            finish_block()
            next
          }
          if (index($0, allow_coh) == 1) {
            if (index($0, ev1 ":") > 0) ok1 = 1
            if (index($0, ev2 ":") > 0) ok2 = 1
          }
          next
        }
        in_warn && ev1 != "" {
          if (index($0, ev1 ": ") > 0 && index($0, allow_var) > 0) ok1 = 1
          if (index($0, ev2 ": ") > 0 && index($0, allow_var) > 0) ok2 = 1
        }
        END {
          finish_block()
          exit (seen > 0 && !bad) ? 0 : 1
        }
      '; then
        echo "FAIL [Gate B/${model_upper}]: $k emitted unexpected GenMC 'Warning: Unordered writes!'!" >&2
        echo "$out" >&2
        exit 1
      fi
    fi
    wall_time="$(printf '%s\n' "$out" | sed -nE 's/^Total wall-clock time:[[:space:]]*(.*)$/\1/p' | head -n 1)"
    echo "  [PASS] $k -> 0 errors (${exec_count} complete ${model_upper} executions in ${wall_time:-?})"
  done
done

echo ""
echo "ALL HELIX GC LAYER-6 GENMC (${GENMC_MODELS}) DPOR WEAK-MEMORY GATES PASSED."

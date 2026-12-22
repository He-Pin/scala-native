# Scala Native Helix GC — Agent Workspace & Formal Verification Rules

## 1. Workspace Build & Binary Execution Rules

- **Never place or execute compiled Mach-O / test / benchmark binaries in `/tmp` or `/var/folders`**. Always build and execute inside `target/Debug/` (debug/sanitizer/assertion builds) or `target/Release/` (release/benchmark builds), and pass `TMPDIR="$PWD/target/Debug"` to scripts that create temporary binaries.
- **Formatting & Linting**:
  - Always export `CLANG_FORMAT_PATH=/Library/Developer/CommandLineTools/usr/bin/clang-format` before running `./scripts/clangfmt`, `./scripts/check-lint.sh`, or `git commit` (never use `--no-verify`).
  - Always pass `CHECK_MODIFIED_ONLY=1` when running `./scripts/scalafmt` or `./scripts/check-lint.sh`.
- **32-bit Compile Guard**: Every Helix GC C file under `nativelib/src/main/resources/scala-native/gc/helix/` must begin with `#include <stdint.h>` followed by `#if defined(SCALANATIVE_GC_HELIX) && (UINTPTR_MAX == UINT64_MAX)` and pass 32-bit syntax audit (`clang -fsyntax-only -target i386-unknown-linux-gnu ...`).
- **ABI & Layout Invariants**: Preserve `sizeof(HelixRegion) == 64` and `HelixBarrierState` struct layout matching `Lower.scala`. Keep the modular Helix C layout (`HelixYoungGC.c`, `HelixOldMark.c`, `HelixOldEvac.c`, `HelixWorkers.c`, `HelixCollectorInternal.h`).
- **Commit Hygiene**: Use MMR format (`Motivation / Modification / Result`), one logical change per commit, zero AI/`Co-authored-by` trailers, no force-push, and never push to `origin` unless explicitly instructed.
- **Mandatory Pre-Commit Adversarial Review (`qodercli`)**: Before EVERY `git commit`, MUST run an independent adversarial code review of the full staged/unstaged diff using `qodercli` (e.g., `qodercli -p --no-session-persistence ...`), inspect every finding critically with `file:line` evidence, fix all valid correctness/concurrency/performance/edge-case defects, re-run verification gates, and re-review until clean. Never commit without passing the `qodercli` adversarial review gate.

---

## 2. Helix GC 4-Layer Formal & Quantitative Verification Gate

Qualitative formal proofs (standard Lean safety invariants and non-deterministic TLA+) catch **correctness / safety** bugs (dangling pointers, lost dirty cards, deadlocks), but are blind to **parallel work-span skew / multi-core stragglers** (e.g., 1 worker swallowing a 16 MB Humongous array while 15 cores sit idle).

Any change touching Helix GC concurrency protocols, barriers, card/region parallel cursors, work queues, preemption, or scheduling **must pass all 4 layers** before landing:

### Layer 1 — Qualitative Concurrency Safety (Unbounded Lean 4 + Apalache TLA+)
- **Lean 4.19.0 (`nativelib/src/test/formal/helix/HelixConcurrentGC.lean` & `HelixPinRescue.lean`)**:
  - Core/Std library only (no `Mathlib`, no external Lake network deps), zero `sorry`, verified by `#print axioms` (rejecting `sorryAx`, `Classical.choice`, `Lean.ofReduceBool`, `Lean.trustCompiler`).
  - `HelixConcurrentGC.lean` must preserve the 5 concurrency safety invariants: `Inv1_NoDangling`, `Inv2_CrossGenDirtyCards`, `Inv3_PreemptReclaimIsolation`, `Inv4_DualDomainIsolation`, `Inv5_NoDeadlockProgress`.
  - `HelixPinRescue.lean` must preserve the 29-bit `lockWord` monitor identity hash ABI proofs, unbounded 512B-aligned recycled-gap disjointness & `tams == top` guard proofs, 8 pin-rescue safety & anti-thrashing invariants (`Inv1..Inv8_NoProactiveGapThrashing`), and unbounded amortized progress theorem (`amortized_gaps_consumed_before_proactive_gc`).
- **Apalache 0.63.0 (`nativelib/src/test/formal/helix/HelixConcurrentGC.tla` + `HelixPinRescue.tla` + `.cfg`)**:
  - Full Snowcat `@type:` annotations on all constants, variables, and operators; verified with `typecheck` + `check` (+ `simulate` in `--quick` mode) on Java 21+.

### Layer 2 — Quantitative Work-Span / Brent's Theorem Proofs (Lean 4 + Virtual-Clock TLA+)
- **Lean 4.19.0 (`nativelib/src/test/formal/helix/HelixWorkSpan.lean`)**:
  - Machine-checked unbounded **Brent's Theorem** for Min-Time-Advance parallel dispatch:
    `P * Makespan <= TotalWork + (P - 1) * S` and Over-Decomposition guarantee `4 * P * Makespan <= 5 * TotalWork` whenever `TotalWork >= 4 * P * S`.
  - Proves Two-Gear Cursor span bound (`activeCards <= fineBatch`), zero empty-region card-table DRAM reads (`emptyDramReads = 0`), bounded Fast-Gear empty skips (`<= 1` per region, coalesced across contiguous `Inactive` runs), and constructive counterexample for legacy `cardBatch = cardsPerRegion`.
- **Quantitative Virtual-Clock TLA+ (`nativelib/src/test/formal/helix/HelixWorkSpan.tla` + `.cfg`)**:
  - Uses ghost virtual clocks `workerTime[w]` and Min-Time-Advance scheduling (`workerTime[w] <= workerTime[u]`) over symbolic adversarial heap topologies (`FREE`, sparse `ACTIVE` tails, concentrated dirty `HUMONGOUS` arrays).
  - Apalache's Z3 backend asserts `Inv_ZeroEmptyDramReads`, `Inv_EmptyStepsBounded`, `Inv_SpanBounded`, and `Inv_BrentMakespan` at every state and termination.

### Layer 3 — Z3 SMT Adversarial Counterexample Search & 5-Topology Simulator
- **Script**: `scripts/check-helix-workspan.py` (uses isolated `target/Debug/formal-tools/z3-venv` Python Z3 solver).
- **SMT Gate A**:
  - Self-test must confirm Z3 returns `SAT` with a concrete adversarial counterexample when `cardBatch = cardsPerRegion` (12 GB / 8 MB regions / 16 MB Humongous array -> only 2 chunks).
  - Must return `UNSAT` (zero counterexamples) for Helix's Two-Gear Cursor (`fineBatch = 64` cards = 32 KiB) across all `(regionSize ∈ [256 KB .. 128 MB]) × (P ∈ [4 .. 64])` under the Over-Decomposition assertion `max_single_batch_work * (4 * P) <= total_dirty_work` (for `total_dirty_work >= 4 * P * fine_batch * dirty_card_cost`).
- **Discrete-Event Simulator Gate B**:
  - Simulates 5 adversarial multi-GB heap topologies (`12GB_16MB_Humongous_Skew`, `128GB_Sparse_Tail_Cluster`, `8GB_Sparse_Old_Fragments`, `64GB_Pinned_Young_Burst`, `12GB_CSet_Interleaved`) at `P = 8, 16`: asserts Imbalance Factor `IF <= 1.35`, parallel efficiency `>= 75%`, `empty_dram_reads == 0`, and `fast_skips <= 2 * numRegions`.

### Layer 4 — Runtime Self-Diagnostic Skew Gate & Multi-Config C Test Matrix
- **Two-Gear Card Cursor Rule**: Never couple empty-region skip stride to active-card scan stride. All parallel card-scanning phases (`helix_workerYoungEvac`, `helix_workerOldUpdateRefs`, `helix_workerOldBuildRSet`) must use Fast Gear (monotonic CAS skipping contiguous `Inactive` runs and unallocated `[topCard, regionEndCard)` tails with zero DRAM reads) + Fine Gear (`<= 64` cards = 32 KiB per active claim).
- **Runtime Imbalance Factor (IF) Guard**: Parallel Young card sweep records per-worker scanned cards (`youngWorkerCardsScanned[]`) and computes `IF = (P * max_w(W_w)) / sum(W_w)` after completion; warns when `totalActiveCards >= 4 * P * 64` and `IF > 2.5`, and C tests assert balanced multi-worker fanout (`IF <= 1.5`) on concentrated multi-MB dirty Humongous arrays.
- **Required Verification Commands**:
  ```bash
  # 1. Full 4-layer formal + quantitative gate (Lean 4 + Apalache + Z3 Work-Span)
  ./scripts/check-helix-formal.sh          # or --quick for fast iteration
  ./scripts/check-helix-workspan.py        # standalone Z3 + 5-topology gate

  # 2. C unit & concurrency test suite (default + ASan + UBSan + TSan + compact)
  TMPDIR="$PWD/target/Debug" ./scripts/test-helix-c.sh
  TMPDIR="$PWD/target/Debug" ./scripts/test-helix-c.sh --asan
  TMPDIR="$PWD/target/Debug" ./scripts/test-helix-c.sh --ubsan
  TMPDIR="$PWD/target/Debug" ./scripts/test-helix-c.sh --tsan

  # 3. Formatting & lint
  CLANG_FORMAT_PATH=/Library/Developer/CommandLineTools/usr/bin/clang-format \
    CHECK_MODIFIED_ONLY=1 ./scripts/check-lint.sh
  ```

### Isolated Formal Toolchain Paths (Do Not Pollute Global Environment)
- Lean `4.19.0`: `target/Debug/formal-tools/lean-extract/lean-4.19.0-*/bin/lean`
- Apalache `0.63.0` (requires Java 21+): `target/Debug/formal-tools/apalache-extract/apalache-0.63.0/bin/apalache-mc`
- Z3 Python venv: `target/Debug/formal-tools/z3-venv/bin/python`

---

## 3. Mandatory Pre-Commit Adversarial Review Gate (`qodercli`)

Before **every** `git commit`, run an adversarial review using `/Users/hepin/.local/bin/qodercli` (non-interactive `-p --no-session-persistence`) against the current diff and modified files:

```bash
qodercli -p --no-session-persistence --permission-mode dont_ask \
  "Perform a ruthless adversarial code review of the current git diff in this repository. Focus on concurrency races, memory ordering, GC barriers/pinning/safepoints, ABI/32-bit guards, performance regressions/thrashing, and edge cases. Cite exact file:line evidence for every real defect."
```

- Every credible blocker/defect flagged by `qodercli` must be fixed (or disproved with concrete `file:line` / test / formal proof evidence), followed by re-running the affected verification gates (`check-helix-formal.sh`, `test-helix-c.sh`, `check-lint.sh`) and a confirming pass before creating the commit.

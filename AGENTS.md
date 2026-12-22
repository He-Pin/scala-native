# Scala Native Helix GC — Agent Workspace & Formal Verification Rules

## 1. Workspace Build & Binary Execution Rules

- **Never place or execute compiled Mach-O / test / benchmark binaries in `/tmp` or `/var/folders`**. Always build and execute inside `target/Debug/` (debug/sanitizer/assertion builds) or `target/Release/` (release/benchmark builds), and pass `TMPDIR="$PWD/target/Debug"` to scripts that create temporary binaries.
- **Formatting & Linting**:
  - Always export `CLANG_FORMAT_PATH=/Library/Developer/CommandLineTools/usr/bin/clang-format` before running `./scripts/clangfmt`, `./scripts/check-lint.sh`, or `git commit` (never use `--no-verify`).
  - Always pass `CHECK_MODIFIED_ONLY=1` when running `./scripts/scalafmt` or `./scripts/check-lint.sh`.
- **32-bit Compile Guard**: Every Helix GC C file under `nativelib/src/main/resources/scala-native/gc/helix/` must begin (after any optional `#ifdef __linux__` `_GNU_SOURCE` feature-test preamble) with `#include <stdint.h>` followed by `#if defined(SCALANATIVE_GC_HELIX) && (UINTPTR_MAX == UINT64_MAX)` and pass 32-bit syntax audit (`clang -fsyntax-only -target i386-unknown-linux-gnu ...`).
- **ABI & Layout Invariants**: Preserve `sizeof(HelixRegion) == 64` and `HelixBarrierState` struct layout matching `Lower.scala`. Keep the modular Helix C layout (`HelixYoungGC.c`, `HelixOldMark.c`, `HelixOldEvac.c`, `HelixFullGC.c`, `HelixStwRoots.c`, `HelixAlloc.c`, `HelixDecay.c`, `HelixWorkers.c`, `HelixCollectorInternal.h`, `HelixHeapInternal.h`).
- **Commit Hygiene**: Use MMR format (`Motivation / Modification / Result`), one logical change per commit, zero AI/`Co-authored-by` trailers, no force-push, and never push to `origin` unless explicitly instructed.
- **Mandatory Pre-Commit Adversarial Review Pipeline (Self-Review First -> Independent Subagent + `qodercli`)**: Before EVERY `git commit`, MUST execute in strict order:
  0. **Self-Adversarial Review First (Token-Saving Pre-Gate)**: Before invoking any external reviewer, re-read the full `git diff` and every new/modified file critically across all 6 audit dimensions, run all affected verification modes (including both `--quick` and full gates, sanitizers, 32-bit audit, and lint), and fix every self-found issue until **0 self-identifiable defects remain**.
  1. **Dual Independent Adversarial Review (Only After Stage 0 Is Clean)**: Run BOTH in parallel:
     - An **independent review subagent** (`invoke_subagent`, isolated context receiving only the diff, changed files, and verification outputs — never the author's reasoning narrative — to eliminate confirmation bias), AND
     - An independent **`qodercli`** adversarial code review (`qodercli -p --no-session-persistence ...`).
  Inspect every finding from both reviewers critically with `file:line` evidence, fix all valid correctness/concurrency/performance/edge-case defects, re-run verification gates, and pass confirming reviews from BOTH gates until clean (`0 BLOCKERS / 0 MAJORS`). Never commit without completing Stage 0 and passing both the independent subagent review and `qodercli` adversarial review gates.

---

## 2. Helix GC 6-Layer Formal & Quantitative Verification Gate

Qualitative formal proofs (standard Lean safety invariants and non-deterministic TLA+) catch **correctness / safety** bugs (dangling pointers, lost dirty cards, deadlocks), but are blind to **parallel work-span skew / multi-core stragglers** (e.g., 1 worker swallowing a 16 MB Humongous array while 15 cores sit idle), **multi-cycle adaptive pacing collapses**, and **C11/ARMv8 weak-memory reorderings** on lock-free atomics.

Any change touching Helix GC concurrency protocols, barriers, card/region parallel cursors, work queues, preemption, pacing, grouping, or scheduling **must pass all 6 layers** before landing:

### Layer 1 — Qualitative Concurrency Safety (Unbounded Lean 4 + Apalache TLA+)
- **Lean 4.19.0 (`nativelib/src/test/formal/helix/HelixConcurrentGC.lean`, `HelixPinRescue.lean`, `HelixDeltaDemotion.lean`)**:
  - Core/Std library only (no `Mathlib`, no external Lake network deps), zero `sorry`, verified by `#print axioms` (rejecting `sorryAx`, `Classical.choice`, `Lean.ofReduceBool`, `Lean.trustCompiler`).
  - `HelixConcurrentGC.lean` must preserve the 5 concurrency safety invariants: `Inv1_NoDangling`, `Inv2_CrossGenDirtyCards`, `Inv3_PreemptReclaimIsolation`, `Inv4_DualDomainIsolation`, `Inv5_NoDeadlockProgress`.
  - `HelixPinRescue.lean` must preserve the 29-bit `lockWord` monitor identity hash ABI proofs, unbounded 512B-aligned recycled-gap disjointness & `tams == top` guard proofs, 8 pin-rescue safety & anti-thrashing invariants (`Inv1..Inv8_NoProactiveGapThrashing`), and unbounded amortized progress theorem (`amortized_gaps_consumed_before_proactive_gc`).
  - `HelixDeltaDemotion.lean` must preserve 3-state card `CAS(0 -> 2)` mutator-write preservation, multi-group future-group RSet coverage (`Inv1_NoDanglingFutureGroup`), Old->Young preservation (`Inv2_CrossGenYoungPreserved`), idle zero-invariants (`Inv3_IdleCardTablesZero`), and amortized `O(|DeltaCards|)` zero spurious Group-1 rescan (`Inv4_NoSpuriousG1YoungRescan`).
- **Apalache 0.63.0 (`nativelib/src/test/formal/helix/HelixConcurrentGC.tla` + `HelixPinRescue.tla` + `HelixDeltaDemotion.tla` + `.cfg`)**:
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

### Layer 4 — Runtime Full-Phase Skew Oracle, Microarchitecture Roofline/MCA & Multi-Config C Test Matrix
- **Two-Gear Card Cursor Rule**: Never couple empty-region skip stride to active-card scan stride. All parallel card-scanning phases (`helix_workerYoungEvac`, `helix_workerOldUpdateRefs`, `helix_workerOldBuildRSet`) must use Fast Gear (monotonic CAS skipping contiguous `Inactive` runs and unallocated `[topCard, regionEndCard)` tails with zero DRAM reads) + Fine Gear (`64` cards = 32 KiB per active claim, aligned to a 64B cache-line boundary).
- **Full-Phase Zero-Contention `HelixWorkerMetrics` Skew Oracle**: Every parallel GC phase (`YoungEvac`, `OldMark`, `FullMark`, `OldBuildRSet`, `OldEvacGroup`, `OldUpdateRefs`, `OldMergeCards`, `ReclaimRegions`) accumulates pure local register counters (`workUnits`, `bytesProcessed`, `stallSpins`) and writes once at worker exit into cache-line-padded `heap->workerMetrics[workerId]`:
  - Helper workers use IDs `0..HELIX_MAX_GC_THREADS - 1`; the dispatching coordinator uses dedicated slot `HELIX_WORKER_ID_COORDINATOR = HELIX_MAX_GC_THREADS` (so mid-task `HelixHeap_EnterChasingMode` worker spawns never collide with the coordinator and are included in join aggregation); lockless fallback & Finish-Young/Reclaim-Young STW paths pass `HELIX_WORKER_ID_FALLBACK = -1` (strict no-op, TSan race-free).
  - `helix_dispatchTaskLocked` aggregates per-task `workIF` and `bytesIF` (`P * max(W_i) / sum(W_i)`) into `heap->taskSkewReports[task]` (preserving primary reports across empty resumed tail slices) and warns when significant parallel phases exceed `IF > 2.5` (`YoungEvac` warns on `workIF > 2.5` via its card-scan warning and on `bytesIF > 2.5` via `helix_aggregateTaskSkewReport`). C tests (`Test 35` & `Test 42`) verify non-vacuous multi-worker fanout (`workers >= 2`, `IF <= 2.5`), real `HELIX_WORKER_ID_FALLBACK` isolation, and hardware cache-line `offsetof` separation (`HelixActiveRegionPool`, `HelixWorkerMetrics`, `HelixEvacCopierStripe`, parallel cursors).
- **Microarchitecture Roofline, Cache-Line False-Sharing & Hot-Path SIMD/MCA Gates**:
  - `scripts/check-helix-roofline.py`: enforces compile-time & compiled host `offsetof` cache-line isolation across hot concurrent `HelixHeap` structures (with `TMPDIR` pinned under `target/Debug/formal-runs/roofline/`), verifies 64B fine-batch (`== 64`) and 128B bulk clear/merge card-batch alignment, derives phase memory traffic directly from `HelixConstants.h` shifts, and validates `HelixWorkers.c`'s `maxUsefulThreadsForTask` formulas (`YoungEvac`, `OldMark`/`FullMark`, `OldBuildRSet`/`OldUpdateRefs`, `OldMergeCards`, `ReclaimRegions`) against analytical DRAM bandwidth saturation & wakeup latency (`Apple_M4_10C`, `Cloud_16C_DDR4`, `Server_64C_DDR5`).
  - `scripts/check-helix-mca.sh`: compiles Helix's 6 hottest SIMD/SWAR/write-barrier kernels (including `HelixSimd_FindNextDirtyCardTriple` and the atomic monotonic inline card store) under `target/Debug/formal-runs/mca/`, always verifies single-open/single-close MCA regions (no tail-duplicated `LLVM-MCA-END`), hardware SIMD emission (ARM64 NEON; x86_64 SSE2 + AVX2) & instruction-count budgets, and runs cycle-accurate `llvm-mca` IPC & `Block RThroughput` floors whenever `llvm-mca` is installed.
- **Required Verification Commands**:
  ```bash
  # 1. Full 6-layer formal + quantitative + microarchitecture + GenMC gate
  ./scripts/check-helix-formal.sh          # or --quick for fast iteration
  ./scripts/check-helix-workspan.py        # standalone Layer 3 Z3 + 5-topology gate
  ./scripts/check-helix-pacing.py          # standalone Layer 5 Pacing DES + Hypothesis gate
  ./scripts/check-helix-roofline.py        # standalone Roofline + host offsetof cache-line gate
  ./scripts/check-helix-mca.sh             # standalone SIMD/instruction-budget + optional llvm-mca gate
  ./scripts/check-helix-genmc.sh           # standalone Layer 6 GenMC RC11 + ARMv8 DPOR gate

  # 2. C unit & concurrency test suite (default + ASan + UBSan + TSan + compact)
  TMPDIR="$PWD/target/Debug" ./scripts/test-helix-c.sh
  TMPDIR="$PWD/target/Debug" ./scripts/test-helix-c.sh --asan
  TMPDIR="$PWD/target/Debug" ./scripts/test-helix-c.sh --ubsan
  TMPDIR="$PWD/target/Debug" ./scripts/test-helix-c.sh --tsan

  # 3. Formatting & lint
  CLANG_FORMAT_PATH=/Library/Developer/CommandLineTools/usr/bin/clang-format \
    CHECK_MODIFIED_ONLY=1 ./scripts/check-lint.sh
  ```

### Layer 5 — Multi-Cycle Pacing & Grouping DES + Hypothesis Phase-Transition Gate
- **Script**: `scripts/check-helix-pacing.py` (uses isolated `target/Debug/formal-tools/z3-venv` Python + `hypothesis` when invoked via `check-helix-formal.sh` or fallback re-exec, unconditionally pinning `HYPOTHESIS_STORAGE_DIRECTORY` under `target/Debug/formal-runs/hypothesis` with `database=None`).
- **Self-Test Gate A**:
  - Must catch broken no-headroom pacing (Full STW / emergency pin collapse), missing `recycledGapMisses < 4` escape, legacy fixed-reserve `hysteresisFloor` overshoot on fixed-cap large heaps, missing recycled-gap proactive trigger suppression (`proactive_gc_wasted_gaps > 0`), and legacy `yCount == 0` `committed` denominator emergency-floor (`free <= reserveR + 2`) & partial-CSet truncation when Old/Humongous occupancy precedes Young GC #1.
- **Multi-Cycle DES Scenarios Gate B**:
  - Simulates 7 adversarial multi-cycle workloads across `8 MB .. 128 GB` heaps (`32M` survival jump `5% -> 75%`, `4G` http4s + 16 MB Humongous mid-Phase-4 with verified concurrent YGC & Humongous overlap, `128G / 64-core` Pekko Actor dynamic tenuring `2 -> 8 -> 2`, `16G` high-promotion Old fragmentation, `8M` tight VT pin-rescue recycled gaps + real 4-miss Humongous escape, `64G` oscillating sawtooth + 32 MB Humongous, and `16G` tight multi-group Hand-Over-Hand expansion `4..16` groups).
- **Hypothesis Stateful Fuzzer Gate C**:
  - `RuleBasedStateMachine` explores randomized survival jumps, proportional allocation bursts, Humongous injections, Old death waves, and pin-rescue recycled-gap cycles across `32 MB .. 128 GB` (including fixed-cap large heaps), asserting region accounting conservation, tenuring bounds, grouping feasibility, `oldTriggerMinRegions <= committed - reserveR - 2` (whenever `committed > reserveR + 2` and `oldTriggerMinRegions > 0`), zero proactive gap thrashing, zero unjustified Full-STW collapse under provisioned live sets (`<= 55%` live and `<= 25%` pinned), and non-vacuous coverage telemetry.

### Layer 6 — GenMC RC11 & ARMv8 DPOR Lock-Free Weak-Memory Verification
- **Microkernels (`nativelib/src/test/formal/helix/genmc/*.c`) & Runner (`scripts/check-helix-genmc.sh`)**:
  - Exhaustively model-checks 9 C11 lock-free/hybrid weak-memory kernels mirroring exact production Helix memory orders under **both `--rc11` and `--arm8`** Dynamic Partial Order Reduction (auto-detecting native `genmc` or Docker `genmc/genmc:latest`, wired as step `[4c/5]` of `scripts/check-helix-formal.sh`; pass `REQUIRE_GENMC=1` to fail-closed in CI environments):
    1. `span_queue_dpor.c`: Green Tea `spanQueueState` (`IDLE -> SINGLE|rep -> MULTI`), `liveBitmap` (`seq_cst`), acquire-fence diff, non-atomic `scannedBitmap` race freedom, and Dekker post-release relaxed re-check (`HelixOldMark.c`, `HelixSimd.h`).
    2. `two_gear_cursor_dpor.c`: Two-Gear monotonic CAS card cursor exact-once active coverage, zero empty-region/tail reads, and non-atomic data-race freedom (`HelixYoungGC.c`, `HelixOldMark.c`).
    3. `bitmap_materialize_dpor.c`: `HelixRegion.bitmapState` (`ANCHORS_ONLY -> MATERIALIZING -> FULL`) exclusive materialization and `HelixBitmap_TestRelaxed` visibility (`HelixHeap.c`, `HelixOldMark.c`).
    4. `futex_sync_dpor.c`: Linux `g_helixResumeEpoch` / `g_helixResumeWaiters` `FUTEX_WAIT_PRIVATE` / `FUTEX_WAKE_PRIVATE` zero-lost-wakeup, pre-sleep acquire spin bypass, and post-`EAGAIN` `stopThreads == false` & non-atomic STW payload visibility proof (`HelixSynchronizer.c`).
    5. `evac_abort_dpor.c`: Dual-domain striped copier quiesce Dekker protocol (`evacStripe` + `evacAbortState`) proving zero post-quiesce forwarding and race-free To-Space payload publication (`HelixCollector.c`, `HelixObject.h`).
    6. `delta_demotion_dpor.c`: Phase 4 `workerOldMergeCards` / `workerYoungEvac` `CAS(CLEAN -> YOUNG_ONLY)` racing with mutator inline 2-instruction monotonic `store 1` write barrier (`Lower.scala`, `HelixBarrier.h`, `HelixOldEvac.c`, `HelixYoungGC.c`) plus non-vacuous Phase 4.3 `oldGroupCardSnapshot` release-acquire late-copy handoff and `YOUNG_ONLY (2)` promotion `oldDeltaCards` marking.
    7. `chasing_mode_dpor.c`: Multi-mutator `stalledMutators` + `workerLock`-serialized `chasingMode` lifecycle proving zero exit-order leak and zero premature-clear race against active chasing mutators (`HelixAlloc.c`, `HelixWorkers.c`).
    8. `emergency_reserve_dpor.c`: Concurrent `HelixHeap_RefillEmergencyReserve` CAS (`UINT32_MAX -> r->id`, free-on-loss) racing with `HelixHeap_BeginEmergencyAllocation` proving zero leaked `HELIX_REGION_RESERVED` regions and exact `(!emergencyClaimed) <=> (emergencyRegionId != UINT32_MAX)` ownership (`HelixAlloc.c`, `HelixHeap.c`).
    9. `membarrier_handshake_dpor.c`: Asymmetric `HelixMutatorThread_Admit` (`stackTop = tagged` + `atomic_signal_fence` + `stopThreads` acquire + relaxed `CAS(tagged -> 0)`) paired with coordinator `MEMBARRIER_CMD_PRIVATE_EXPEDITED` and `HelixMutatorThread_IsAtSafepoint` (`stackTop`-before-`state` acquire order) (`HelixSynchronizer.c`, `HelixMutator.c`) proving strict STW mutual exclusion and race-free Managed heap / captured register publication (with independent Gate A self-tests for omitted `membarrier` and reversed `state`-before-`stackTop` read order).
  - **Gate A (Negative Self-Tests)**: Every kernel MUST fail with a recognized GenMC safety/race/assertion error under `-DHELIX_GENMC_BROKEN_MODEL=1` (rejecting Docker/compile failures as errors).
  - **Gate B (Production Proofs)**: Every kernel MUST complete without `--unroll` truncation with `No errors were detected`, zero unexpected `Warning: Unordered writes!`, and `> 0` complete executions explored under both RC11 and ARMv8.

### Isolated Formal Toolchain Paths (Do Not Pollute Global Environment)
- Lean `4.19.0`: `target/Debug/formal-tools/lean-extract/lean-4.19.0-*/bin/lean`
- Apalache `0.63.0` (requires Java 21+): `target/Debug/formal-tools/apalache-extract/apalache-0.63.0/bin/apalache-mc`
- Z3 + Hypothesis Python venv: `target/Debug/formal-tools/z3-venv/bin/python`
- GenMC `0.20.0` (RC11/ARMv8 DPOR): native `genmc` or Docker `genmc/genmc:latest`

---

## 3. Mandatory Pre-Commit Adversarial Review Pipeline (Self-Review -> Independent Subagent + `qodercli`)

Before **every** `git commit`, follow this two-stage pipeline strictly (never waste external review tokens on defects catchable locally):

### Stage 0 — Mandatory Self-Adversarial Review (Fix Until 0 Self-Found Defects)
- Inspect the full `git diff` and all untracked files to be committed line-by-line across all 6 audit dimensions (correctness & formula parity, concurrency/memory-ordering/UB, GC barriers/pinning/safepoints, ABI/32-bit guards, performance/thrashing/vacuous tests, edge cases & doc/CLI hygiene).
- Run every affected verification command and mode locally (including BOTH `--quick` and full formal/pacing scripts, sanitizer builds, 32-bit syntax audit, and `check-lint.sh`).
- Fix every issue found and re-audit until **you can no longer find any remaining defect**. Only then escalate to Stage 1.

### Stage 1 — Parallel Dual Independent Adversarial Review (Independent Subagent + `qodercli`)
Once Stage 0 is completely clean, run **both** independent adversarial review gates in parallel against the current diff and modified files:

1. **Independent Subagent Review (Persistent Reviewer Reuse for KV Cache)**:
   - Reuse a single persistent read-only review subagent across passes and adjacent GC commits via `send_message` so its Helix GC codebase context and KV Cache are preserved (only launch a fresh reviewer via `invoke_subagent` when none exists yet, when context grows very large across many features, or when switching to an unrelated subsystem). Pass ONLY the git diff / modified file paths and test outputs (never the author's reasoning narrative) to perform a 6-dimension adversarial audit (correctness, concurrency/memory-ordering, GC barriers/pinning/safepoints, ABI/32-bit guards, performance/thrashing, edge cases) with exact `file:line` evidence and an explicit `BLOCKER / MAJOR / MINOR` verdict.
2. **External `qodercli` Adversarial Review**:
   ```bash
   qodercli -p --no-session-persistence --permission-mode dont_ask \
     "Perform a ruthless adversarial code review of the current git diff in this repository. Focus on concurrency races, memory ordering, GC barriers/pinning/safepoints, ABI/32-bit guards, performance regressions/thrashing, and edge cases. Cite exact file:line evidence for every real defect."
   ```
   - For large multi-file diffs where multi-turn tool loops stall, pipe exact `git diff` (plus full contents of new files, split into ~50 KB slices if needed) into single-pass `qodercli -p --no-session-persistence --tools "" --reasoning-effort medium -- "..." < slice.diff`.

- Every credible blocker/major defect flagged by **either** the independent subagent or `qodercli` must be fixed (or disproved with concrete `file:line` / test / formal proof evidence), self-audited again (Stage 0 on the fix), followed by re-running the affected verification gates (`check-helix-formal.sh`, `test-helix-c.sh`, `check-lint.sh`) and confirming passes from both gates before creating the commit.

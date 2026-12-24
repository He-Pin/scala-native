# Helix GC Master Engineering Roadmap — Wave 0 → Wave 3 (Sub-1ms Concurrent Generational GC)

> **Branch**: `feat/helix-gc` (push ONLY to `fork/feat/helix-gc`, NEVER `origin`)
> **User-Aligned Decisions (Locked)**:
> - **Card Size (A1)**: Keep 512B default; measure `OLD_LEAF` + `scannableRegionBitmap` + ForkJoin first; run 128B A/B ONLY if 12G giant sparse `Object[]` card scanning remains a bottleneck.
> - **Wave Order (A2)**: Execute strictly `Wave 0 → Wave 1 → Wave 2A → Wave 2B (including 4× Super-Region + 2 MiB THP coalescing) → Wave 3.1 (Multi-Seed Fuzz) → Wave 3.2 (True 32-bit Helix GC port, LAST)`.
> - **Benchmark-Win-Before-Review Gate (A3)**: Never initiate Stage 1 dual independent review on any Wave until quiet `./bench/helix/run.py` benchmarks decisively beat the previous Wave AND meet `< 1.0 ms` STW (`0` non-OOM Full-STW, `0 evacAbort`, `0` errors).
> - **`qodercli` Invocation (A4)**: Never pass `-m <model>` when invoking `qodercli`; use `VALIDATION.md`'s single-pass sliced flags sequentially, preserving dual independent Stage-1 review.
> - **Strict Apache-2.0 Clean-Room Compliance**: All runtime & compiler code is strictly clean-room Apache-2.0. Never read GPLv2 collector implementations; public academic papers, public control-theory specs, Apache-2.0 runtimes (Chez Scheme, Kotlin/Native), and BSD-3-Clause runtimes (Go) are license-compatible references.
>
> **Goal**: Maintain 0-crash soundness, make **`sjsonnet`** (primary flagship workload — 12-case real-world + microbenchmark suite & 11-tier `16M..12G` ladder) decisively crush `Commix` on wall-clock, RSS, cold-start, and sub-1ms STW, comprehensively beat `Commix` across HTTP/2 gRPC (`Echo`, `NestedDTO`, `ServerStream`, `BidiStream`), `scalafmt --test`, and `http4s`, and achieve sub-millisecond STW across `16M .. 128G+` heaps with high throughput, compact memory density, and zero-tuning adaptability.

---

## 0. Non-Negotiable Architecture Invariants & Anti-Conflict Rules

Every wave MUST strictly uphold all 11 invariants — with **Invariant #0 as the supreme North Star**:

0. **SUPREME NORTH STAR — Always `STW < 1.0 ms` (Extreme Latency Iron Law)**:
   - **Every GC pause (`young_stw`, `old_mark_stw`, `old_group_stw`) MUST target `< 1.0 ms` max (both STW Work AND TTSP)** across `16M .. 128G+` heaps. Any pause `>= 1.0 ms` (or any non-OOM Full-STW collapse / `evacAbort`) is treated as a **P0 defect** to be root-caused (splitting `TTSP` vs `STW Work` vs `rescue` vs `reclaim` vs `coOld`) and eliminated structurally.
   - **Zero `O(committedRegions)` / `O(heapSize)` work inside ANY STW**:
     - `Init-Young` / `Finish-Young`: $O(\text{YoungRegions} + \text{ActiveStacks}/P)$ via `youngRegionBitmap` (never scan 16k+ Old regions in Young STW).
     - `Init-Group-g` / `Finish-Group-g`: $O(|G_g| + \text{ActiveStacks}/P)$ (clear `cyclePinned` ONLY on `group->regionIds[0..group->count)`, O(1) pointer swaps, zero `memset`/`memcpy` in STW).
     - `Init-Old-Mark` / `Final-Mark`: zero `pinBitmap` scan when `PIN_BITMAP_DIRTY == 0`, O(1) unchanged-VT-stack skip, concurrent pre-Final-Mark SATB drain, parallel STW root/VT-stack/final-drain work.
   - **Zero `evacAbort` & Zero Non-OOM Full-STW**: phase-transition-safe Young CSet budgets + predictive allocation-rate Old trigger + `activeOldGroupToSpaceReserve` + microsecond proportional allocation assist + per-group live-byte cap (`HELIX_MAX_GROUPS = 32`, `256 MiB` cap).
   - **Sub-100 µs TTSP**: concurrent GC phases switch mutator callers to `Unmanaged`, vacate CPU cores when `stopThreads == true`, and chunk large `arraycopy_refs` / `clone_barrier` / Humongous zeroing loops.
1. **64B `HelixRegion` ABI**: `sizeof(HelixRegion) == 64` (`_Static_assert`). Per-region flags (`LEAF`, `PIN_BITMAP_DIRTY`, `LEAF_HIT`, `HAS_FORWARDED`, future `PURE`/`SUPER_HEAD`/`SUPER_CONT`) pack into `_Atomic(uint32_t) regionFlags` — **zero struct growth**.
2. **64B `HelixBarrierState` ABI**: `sizeof(HelixBarrierState) <= 64`, matching `HelixBarriers.GCHelixStateStructTy`.
3. **MPLR '26 §4.5 Hot TLS Line Protection**: `HelixMutatorThread` bytes `0..48` (`tlab`, `allocBitmapBias`, `allocatedBytes`) stay untouched in the first 64B cache line; cold buffers (`oldLvbBuf[32]`, etc.) go strictly at the cold tail.
4. **0-GC Short-Lived CLI Zero Regression**: `scalanative_GC_init()` stays ~22 µs lazy; background pre-warm, cgroup polling, and adaptive CPU-intensity loops activate lazily ONLY after `HelixHeap_EnsureBgCoordinator`.
5. **1× Virtual Reservation**: Maintain `1 × maxHeapSize` virtual reservation, preserving O(1) flat bitmap and card-table indexing.
6. **Card-Aligned Width Parameterization**: Every array-slice alignment MUST use `HELIX_CARD_SIZE / sizeof(HelixRef_t)` (128 elems under 32-bit compressed refs, 64 elems under 64-bit wide refs) — never hardcoded `64`.
7. **LAFF + `TryShrinkTail` Compatibility**: Keep ordinary + Humongous allocation LAFF bottom-up (`freeHotBitmap` → `freeColdBitmap`), NEVER pinning long-lived Humongous objects at `committedRegions - 1` where they would block `HelixHeap_TryShrinkTail`.
8. **3-State Card Table Preservation**: Keep 1-byte/card 3-state encoding (`0=CLEAN`, `1=DIRTY`, `2=YOUNG_ONLY`) + `oldGroupDeltaSnap` O(1) double-buffering (`HelixDeltaDemotion.lean`); do NOT revert `oldDeltaCards` to 1-bit bitmap.
9. **32-bit Compile Guards & Binary Hygiene**: Every `gc/helix/*.c` starts with `#include <stdint.h>` followed immediately by `#if defined(SCALANATIVE_GC_HELIX) && (UINTPTR_MAX == UINT64_MAX)` (until Wave 3.2 enables 32-bit); zero binaries in `/tmp` or `/var/folders`; format ONLY modified C/H files.
10. **Mandatory Pre-Commit Gate (`VALIDATION.md`)**: Every wave commits one cohesive logical change (MMR format, zero AI trailers) ONLY after passing the benchmark-win gate, all 6 formal layers (Lean4, Apalache, Z3, Roofline/MCA, Pacing DES/Hypothesis, GenMC RC11/ARMv8 kernels), all C test configs (`default`/`--asan`/`--ubsan`/`--tsan` × wide/Shift=3/Shift=4), 8-target 32-bit audit, `check-lint.sh`, Stage 0 self-review, and Stage 1 parallel dual review (`0 BLOCKERS / 0 MAJORS`).
11. **Per-Wave SOTA Research & User Confirmation Gate (User Mandate)**: Before starting implementation of **every new wave** (Wave 3.1, Wave 3.2), FIRST research the latest license-compatible industry & academic SOTA, combine those insights with our real `bench/helix/` measurements to produce a sharp spec, and **explicitly confirm with the user before writing any code for that wave**.
12. **Complexity Governance & Zero-Drift Verification Discipline ("给架构做减法")**:
   - *One-In-One-Out Queue Consolidation*: Every new lock-free queue MUST retire an existing queue (e.g., Wave 2B.2 `HelixSpanRing` MUST completely delete and replace `oldSpanQueue`, never coexist); drop any secondary stealing path that nets `< 1.5%` on 8–16 cores.
   - *Pure `HelixPolicy.{h,c}` Separation*: Extract atomic-free pacing, sizing, grouping, and thread-budget calculations into pure-function `HelixPolicy.{h,c}` (leaving concurrent mechanism files frozen) so `scripts/check-helix-pacing.py` compiles and calls the real C functions directly via `ctypes` (`target/Debug/formal-runs/libhelix_policy.{dylib,so}`), eliminating hand-mirrored Python/C model drift.
   - *Data-Gated Wave 2B.3 4× Medium Super-Region*: BEFORE writing 4× Medium Super-Region code, measure `(regionSize/2, 2*regionSize]` internal fragmentation RSS waste across `sjsonnet`, `scalafmt`, `http4s`, and `actor_vt`; implement 4× Medium Super-Region ONLY if measured waste is `>= 3%` RSS — otherwise cut it completely and retain ONLY zero-coupling `FREE`-region 2 MiB `MADV_HUGEPAGE` coalescing.
   - *PR Complexity Budget*: Every Wave 2B+ feature MUST justify its LOC delta with a net benchmark win (`bench/helix/run.py`) or direct soundness/latency defect elimination; enforce `-Wall -Wextra -Werror -Wno-unused-parameter` by default in `scripts/test-helix-c.sh` and automatic `< 1.0 ms` STW / `0 parallel skew` non-zero gating in `bench/helix/run.py`.

---

## Wave 0 — Compressed-Ref Register Pinning Fix & Quiet Baseline (COMPLETED — `0629f5b5a`)

- Fixed LLVM ReleaseFast `-O2` compressed-reference cross-safepoint register hoisting/sinking via zero-instruction `GCHelixPinRefReg` (`asm sideeffect "", "=r,0"`).
- Established 3-pillar baseline across `sjsonnet` (12-case + 11-tier `16M..12G`), `http4s` (11-tier `16M..12G`), HTTP/2 gRPC, and `scalafmt --test`.

---

## Wave 1 — Chez `OLD_LEAF` × Green Tea + NUMA ForkJoin / Chase-Lev & Upstream Main Sync (COMPLETED — `530d1de9f`)

- **Chez `OLD_LEAF` (`space-data`) + `PIN_BITMAP_DIRTY`**: zero-deref Green Tea Phase 1 marking on `OLD_LEAF` regions, parallel sequential `HELIX_TASK_OLD_ACCOUNT_LEAF_BYTES`, 4-phase Fast Gear 1 skip via `scannableRegionBitmap`.
- **CRDT Microarchitecture**: `sweepOldSpan` 1-card register dedup cache + `workerOldBuildRSet` 8-card (32B) relaxed zero-skip.
- **NUMA ForkJoin + Chase-Lev Chunk Deque + Card-Aligned Huge `Object[]` Binary Strip-Mining (`HelixArraySliceQueue`) + 8-Slot Software Prefetch Ring**.
- **Hot-Path Subtractions**: removed redundant `dmb ish` before `TryInstallForwarding`, cold-tail `oldLvbBuf[32]`, compiler dynamic-length `Arrayalloc` card-mark elision.
- **Repeatable In-Repo Benchmark Suite (COMPLETED — `33214b662`)**: unified `./bench/helix/run.py`, `BENCHMARK.md`, `lib/common.py` (fixed Commix + Helix raw CSV STW parser), and `suites/{sjsonnet,http4s_doubling,stress,fuzz}.py`.
- **Benchmark Pillar #5 (COMPLETED)**: `bench/helix/suites/actor_vt.py` + `bench/helix/workloads/actor_vt/` — run as **two strictly separate sub-benchmark processes** (never stacking both live sets inside one 16 GiB process, avoiding macOS memory-compression/swap false TTSP spikes):
  1. `actor_pingpong`: zero-dependency Scala 3 **Pekko-style Million-Actor Ping-Pong** (lock-free MPSC `AbstractNodeQueue` mailbox + `throughput=5` batching + 90% cold / 10% hot pairs: linear `1M actors / GiB` scaling — `64M → 64k`, `256M → 256k`, `256M_tight → 1M` (Helix 0.191 ms STW vs Commix OOM!), `1G → 1M`, `4G → 4M`, `8G → 8M`, **`12G → 12M` actors** at `STWmax = 0.118 ms`, `TTSPmax = 0.045 ms`, `0` Full GC).
  2. `vt_pingpong`: **Real `delimcc_oneshot` Parked Virtual-Thread Ping-Pong** (`1k..150k` parked VTs scaling with heap `64M..12G`, page-size/RAM-capped) — exposed and drove fixing the $O(N^2)$ `specialObjects` registration convoy (replaced with lock-free L1 `specialBuf[128]` + $O(1)$ open-addressed hash + `specialOldPrefix` Finish-Young skip), ZGC-style concurrent coalesced `scalanative_GC_collect()` (eliminating `delimcc_oneshot` Full-STW storms from 213 ms to 0.491 ms at 4k VTs), and STW multi-core burst for `>= 1024` VTs.

---

## Wave 2A — Extreme Sub-1ms STW Engineering, Regression Reversal & Proportional Assist (COMPLETED — `a581355a4`, `4a7c21e74`, `59d831e69`)

**Target**: Enforce **ALWAYS `STW < 1.0 ms` (both STW Work and TTSP)** across `16M .. 12G+`, reverse Wave 1's small-heap & `sjsonnet` spill regressions, eliminate all `evacAbort` / non-OOM Full-STW collapses, and beat Wave 1 decisively.

### 2A.1 Codegen Spill Diet & Right-Sized Pools
- **`HelixLowering.scala` / `HelixCompressedLowering.scala`**: remove `cachedHeapDecodeBase` / `cachedStaticDecodeBase` cross-op pinning (cutting `__text` and stack spills), keep non-null branchless decode/encode elision (`!nullable`), preserve `nullComparedLocals` pre-decode `enc == 0` jump-threaded fast path.
- **Compact Deques, Copy-Pool Caps & OWST Spin-Park**: shrink `HelixChunkDeque` ring (`4096 → 128`), cap `activeOldCopyPool` / `activeOldLeafCopyPool` / `activeSurvivorCopyPool` stripes (`HelixActivePool_InitCopy`), adaptive ForkJoin `maxClaim`, OWST `~50 µs` spin-park breaking immediately on `stopThreads == true`, bounded STW spin-join.

### 2A.2 `HelixAssist.{h,c}` & `HelixTrace.{h,c}` — Zero-`evacAbort`, Sub-1ms STW & Sub-ms TTSP Hardening
- **Phase-Transition-Safe Young CSet & Old-Group Reserves**: tiered fixed-cap Young survival floors (`<=32M` steady low-survival `0.20/0.24`, moderate `0.35/0.40`, `64M..512M` `0.50/0.55`, `>512M` `0.30/0.35`) + predictive elevated-survival Old trigger + `activeOldGroupToSpaceReserve` (`oldCopyStripes + 1` slack, leaving `>= 25%` free regions for mutators) + `HELIX_MAX_GROUPS = 32` with `256 MiB` per-group cap + tiered default nursery soft-cap (`<=16G: 2 GiB`, `<=32G: 4 GiB`, `>32G: 8 GiB`).
- **Proportional Mutator Assist + Sliding-Window CPU Leaky Bucket (Go BSD-3-Clause `mgcpacer.go` / `mgclimit.go` Inspired)**: 10 ms sliding window with 50% CPU cap across lock-free Dekker-gated Young / OldMark / OldEvac micro-slices with 16-object `stopThreads` polling.
- **Zero-`O(committed)` STW & Parallel STW Rescue/Scrub/Final-Mark**:
  - `youngRegionBitmap` O(YoungRegions) `Init-Young` / `Finish-Young` + unconditional `canDeferReclaim = true`;
  - Pre-Final-Mark concurrent SATB pre-drain (up to 2 passes outside STW) + parallel `HELIX_TASK_STW_FINAL_MARK`;
  - `HELIX_REGION_FLAG_HAS_FORWARDED` + parallel `HELIX_TASK_STW_RESCUE_PINNED` & `HELIX_TASK_STW_SCRUB_PINNED`;
  - O(|G|) `cyclePinned` clear in `Finish-Group-g`; `> 32 KiB` stack/root chunking in `HelixStwRoots.c`.
- **TTSP Hardening**:
  - Switch `callerIsMutator` to `Unmanaged` across all concurrent non-STW GC work (`HelixYoungGC.c`, `HelixOldEvac.c`);
  - `HelixSynchronizer_YieldIfStopPending()` in every concurrent worker loop (excluding STW paths via `isConcurrent` / `isParallel` / `!FULL_STW`), vacating cores for the entire STW handshake;
  - Remove hot per-STW `task_set_exception_ports` on macOS (kept at init + slow recovery), calibrated `300 µs` spin + `10 µs` `nanosleep` (eliminating XNU `sched_yield` 10 ms depression and timer-coalescing slop);
  - Chunked safepoint polling in `HelixBarrier.c` (`arraycopy_refs` / `clone_barrier`) and `HelixHeap.c` (256 KiB Humongous zeroing);
  - Zero-I/O `HelixTrace.{h,c}` (`os_signpost` on macOS) + opt-in `GC_HELIX_DIAG_STW_US` telemetry.

---

## Wave 2B — Zero-Drift Hardening, Adaptive Memory Control, Go BSD-3-Clause Green Tea SOTA & Data-Gated Coalescing (USER-APPROVED, NEXT AFTER WAVE 2A)

### 2B.0 Zero-Drift Verification Gates & High-Risk GenMC Blind-Spot Closure (COMPLETED)
Closed all remaining lock-free weak-memory blind spots and eliminated hand-mirrored model drift before adding new concurrent structures:
- **5 Targeted GenMC RC11/ARMv8 Microkernels** (extending the 13 existing kernels → **18/18 landed**, all passing RC11 & ARMv8 Gate A + Gate B):
  1. *(P0 — COMPLETED)* `stw_two_cycle_wake_dpor.c` (upgrading `futex_sync_dpor.c`): 2 back-to-back STW cycles with wake-after-unlock (`FUTEX_WAKE_PRIVATE` / `os_sync_wake_by_address_all`) + `Admit` Dekker gate proving 0 lost wakeups and 0 premature Managed entries during STW #2;
  2. *(P0 — COMPLETED)* `lvb_slot_selfheal_dpor.c`: Mutator A LVB CAS self-heal (`slot: ref -> copy`) racing Mutator B concurrent store (`newRef`, both 32-bit compressed and 64-bit wide slots) + concurrent worker card scan + `oldLvbBuf -> oldLvbCopyQueue` To-Space field visibility before Finish-Group;
  3. *(P1 — COMPLETED)* `active_pool_tlab_dpor.c`: concurrent `HelixActiveRegionPool` stripe strong-CAS (`r->top` advance, exhausted region swap, `allocBitmap` + `youngRegionBitmap` publication) vs observer;
  4. *(P1 — COMPLETED)* `vt_handle_dirty_dpor.c`: `delimcc_oneshot` VT resume (`fields[0] = NULL` `release` store, no SATB barrier) + re-suspend racing Carrier 2 L1 compaction (`acquire` load) & Final-Mark `oldMarkScannedHandle` O(1) skip;
  5. *(P2 — COMPLETED)* `worker_spin_park_dpor.c` (plus `span_ring_spmc_dpor.c` in 2B.2): `workerSignalEpoch`/`ttspActive` 50 µs spin-park-to-condvar transition + `runningWorkersHint` completion barrier.
- **5 Zero-Drift Runtime & CI Gates**:
  1. *(COMPLETED)* `GC_HELIX_VERIFY=1` full-phase STW invariant verifier (`HelixVerify.{h,c}`) checking cross-gen card coverage, `OLD_LEAF` purity, `specialOldPrefix`, copier quiescence, free-bitmap conservation, zero dangling/unupdated CSet refs, plus FIFO `0xDD`/`PROT_NONE` Region Quarantine Ring (`GC_HELIX_QUARANTINE=0..16`, `GC_HELIX_QUARANTINE_PROT=1`, exempt from Invariant #0 `< 1.0 ms` STW gate when enabled);
  2. *(COMPLETED)* `HelixPolicy.{h,c}` pure-function extraction + `ctypes` direct compiled C verification inside `scripts/check-helix-pacing.py` (`target/Debug/formal-runs/policy/libhelix_policy.{dylib,so}`, deleting duplicate hand-copied Python grouping/sizing/tenuring math) + `cbmc_policy_harness.c` bit-precise proof;
  3. *(COMPLETED)* `GC_HELIX_STRESS_EVAC=1` deterministic high-frequency evacuation mode (`[Test 56]` + real runtime verification);
  4. *(COMPLETED)* `HELIX_RACE_POINT()` opt-in micro-chaos jitter macro (`GC_HELIX_RACE_JITTER=1`, exercised under `--tsan` / `--asan` / wide / compressed);
  5. *(COMPLETED)* Default `-Wall -Wextra -Werror -Wno-unused-parameter` + `-Wthread-safety` in `scripts/test-helix-c.sh` + automatic `< 1.0 ms` STW / `0 parallel skew` non-zero exit gating in `bench/helix/run.py`.
- **Zero-Drift External Verification Toolchain (Direct C / LLVM IR / Hardware — No Hand-Copied Models)**:
  1. **Clang `-Wthread-safety` (COMPLETED — `scripts/check-helix-thread-safety.sh`)**: `HELIX_CAPABILITY("mutex")` wrapper in `HelixSyncPrimitives.h`, `HELIX_GUARDED_BY`/`HELIX_REQUIRES`/`HELIX_EXCLUDES` across `HelixSynchronizer.c`/`HelixWorkers.c`/`HelixOldMark.c`, Gate A 5 negative self-tests + Gate B all 21 Helix C TUs (wide + compressed + `-Wunguarded-availability-new -mmacosx-version-min=10.13`).
  2. **CBMC (COMPLETED for Grouping, Assist & Policy — `scripts/check-helix-cbmc.sh`)**: `cbmc 6.11.0` directly verifies production `HelixGrouping.c`, `HelixAssist.c`, & `HelixPolicy.c` (Gate A + Gate B); extend in Wave 3.2 to 32-bit header/granule bitmath.
  3. **`herd7` + `litmus7` (COMPLETED Base Mixed-Size Gate — `scripts/check-helix-herd7.sh`)**: `herd7 7.59 -variant mixed` proves 1B `STRB` (offset `+0` & `+3`) vs 8B SWAR `LDR X` (Gate A `Sometimes` / Gate B `Never`); extend in Wave 2B.2 for NEON 16B `FilterNil` + `litmus7` silicon runs.
  4. **`libFuzzer` (COMPLETED — `scripts/check-helix-libfuzzer.sh`)**: `helix_state_fuzzer.c` linked with real Helix GC under Homebrew LLVM `-fsanitize=fuzzer,address,undefined -DGC_ASSERTIONS` (wide + compressed); scale up in Wave 3.1 to deep multi-minute corpus runs.
  5. **`Alive2` (`alive-tv`, Helix 2.0 / Compiler Changes)**: verify LLVM IR translation equivalence (`poison`/`undef`/aliasing) on core `HelixCompressedLowering.scala` templates and `helix-directbc` `HelixOptimizer.cpp` passes under `-O2`.
  6. **`rr record --chaos` (Linux CI / Nightly Debug Weapon)**: deterministic reverse-execution (`watch -l *bad_slot` + `reverse-continue`) on Linux hardware PMU hosts whenever rare multi-cycle concurrency corruption surfaces.
  - *(Explicitly Avoided Low-ROI Tools: Valgrind Helgrind/DRD — unsupported on Apple Silicon macOS & blind to C11 acquire/release; whole-program Frama-C/KLEE — incompatible with mmap/signal-trap runtime.)*

### 2B.1 New Modular File: `HelixMemoryControl.{h,c}` — Adaptive Startup Expansion, Cgroup CPU/Mem & Soft-Max Controller (COMPLETED)
- **Logarithmic Burst Expansion**: on high startup allocation velocity and GC-CPU-intensity pressure (`>= 37.5%` peak committed utilization), smoothly steps `committed` logarithmically (`32M → 64M → 128M → 192M/256M`), cutting `sjsonnet` 11-case geomean (`1.0738x → 1.0476x`, `perf/realistic2 0.949x`, `go/comparison2 0.952x`, `rw/loki 0.957x`, `rw/tempo 0.994x`) while keeping RSS lower than Commix and `startup/-e1` at `5.15 ms (1.008x)`.
- **Container-Safe Linux Cgroup v1/v2 Memory & CPU Quota (Go BSD-3-Clause `cgroup_linux.go` `pread`)**:
  - Memory limit: probes `/sys/fs/cgroup/memory.max` (hierarchical v2 walk, v1 fallback) when `GC_MAXIMUM_HEAP_SIZE` is unset, reserving `max(15%, 256 MiB)` on `>= 1 GiB` containers (`25%` on `< 1 GiB`);
  - CPU quota: lazily opens cached read-only `cpu.max` / `cfs_quota_us`+`cfs_period_us` fd(s) off the 22 µs startup path, reads via zero-alloc `pread`, closes cleanly on Shutdown & AfterForkChild, and clamps `normalGcThreads`/`chasingGcThreads` to `min(sched_getaffinity, max(1, ceil(quota/period)))`.
- **Explicit `GC_HELIX_SOFT_MAX_HEAP_SIZE` & Adaptive `softMaxRegions` Closed-Loop Controller**:
  - Tracks GC worker CPU time via `CLOCK_THREAD_CPUTIME_ID` (`GetThreadTimes` on Win64); drives `softMaxRegions` with EWMA GC CPU intensity (`GC_HELIX_INTENSITY`, default `5`), logarithmic startup burst, `+25..33%` steady growth, `-10%` idle decay + tail shrink sync, Good-Neighbor `< 12%` host/cgroup free-RAM backoff (`sysctlbyname` on macOS, cgroup `memory.current` / `/proc/meminfo` on Linux, `GlobalMemoryStatusEx` on Win64), `GC_HELIX_MAX_YOUNG_SIZE` override + evac-time nursery tightening (driving `http4s` `16M..12G` to **11/11 tiers `< 1.0 ms` STW**), and `2.56x → 1.5x` Old headroom convergence on `>= 16 GiB` live sets.
- **Lazy Newly-Grown Background Pre-touch + Bounded `MADV_COLLAPSE` + `GC_HELIX_MODE=none` (MPLR '26 Epsilon)**:
  - Pre-touches newly grown `FREE/CLEAN` regions lazily in `oldBgThread` idle ticks (`HELIX_REGION_FLAG_PRETOUCHED`, yielding immediately on `stopThreads == true`, zero 22 µs CLI cold-start cost or hot-server contention) with bounded max-2-attempt Linux 6.1+ `MADV_COLLAPSE`;
  - Runtime `GC_HELIX_MODE=none` Epsilon bypass in `HelixCollector_CheckTriggers`, `HelixCollector_CollectExplicit`, and `HelixAlloc.c` (zero GC cycles/STWs until genuine OOM).
- **Zero-Drift Proofs & Tests**: `[Test 57]` in `helix_gc_test.c` + `cbmc_memory_control_harness.c` (4/4 real-C CBMC proofs).

### 2B.2 Go Runtime BSD-3-Clause Green Tea & SIMD/Verifier SOTA Absorptions (COMPLETED)
1. **Lock-Free Per-Worker `[256]` Local Span Ring + Delayed SPMC Spill (`64 → 16`) + `atomic_uint64_t spanWorkMask` (`HelixSpanRing.h`, `HelixOldMark.c`, legacy `HelixSpanQueue` deleted `-304 LOC`)**: eliminated global `oldSpanQueue` lock contention on Phase 1 marking with NUMA-local-first P2C FIFO tail stealing, lossless 256B overflow chunks, async-signal-safe `ResetAfterFork`, and GenMC #19 RC11/ARMv8 kernel `span_ring_spmc_dpor.c`.
2. **12.5% Span Density Gate + NEON/AVX2 16-Slot Compressed `FilterNil` + `ptrBuf[64]` (`HelixSimd.h`, `HelixOldMark.c`, `HelixYoungGC.c`)**: vector-loads 16 × 4B compressed refs per 64B cache line, filters non-heap/null slots branchlessly into `ptrBuf[64]`, uses `HelixSimd_SpanPopcount16` (ARM64 NEON 23/64 insns, x86_64 AVX2 `vpshufb`/`vpsadbw` 42/64 insns, x86_64 SSE2/v1 28–31/64 insns) with 256-mask anti-cheat rotation in `scripts/check-helix-mca.sh` and 6-model `herd7` mixed-size ARMv8 gate (`card_1b_offset_16b_neon_{broken,ok}.litmus`).
3. **Zero-Extra-RAM `GC_HELIX_CHECKMARK=1` Yuasa-SATB Shadow Verifier & Opt-In RTTI Heap Histogram (`HelixVerify.{h,c}`, `HelixRoots.{h,c}`, `HelixOldEvac.c`)**:
   - Snapshots $t_0$ roots independently inside `Init-Old-Mark STW` (`HelixVerify_CheckmarkRecordInitRootsSTW`) and reuses idle `heap->scannedBitmap` inside `Final-Mark STW` (`HelixRoots_ScanExactRootsSTW` + $t_0$ snapshot with `addr < tams` epoch filter + post-TAMS `ANCHORS_ONLY` / `ObjectTracer` closure) — zero stale-stack false positives, verified by `[Test 58]` Gate A1–A4 + B1–B2 and 5,000-run `GC_HELIX_RACE_JITTER=1` `libFuzzer` (wide + compressed);
   - Opt-in per-class RTTI Live Heap Histogram (`GC_HELIX_HISTOGRAM=1` / `GC_HELIX_HISTOGRAM_TOP=N`), verified on real `sjsonnethelix` ReleaseFull Old/Full GCs;
   - Orthogonal `--checkmark` and `--verify` flags in `bench/helix/run.py` / `suites/fuzz.py` exempting `GC_HELIX_CHECKMARK=1` soundness runs from Invariant #0's `< 1.0 ms` Final-Mark latency gate.
4. **Event-Driven TTSP Wakeup & Unmanaged Humongous Zeroing (`HelixSynchronizer.{h,c}`, `HelixMutator.c`, `HelixHeap.c`, `HelixFullGC.c`, `HelixOldEvac.c`)**:
   - Event-driven `HelixSynchronizer_NotifyMutatorSafepoint` (`os_sync_wait_on_address_with_timeout` on macOS 14.4+ / `FUTEX_WAIT_PRIVATE` on Linux, `250 µs` spin), 3-level `NOINLINE` Unmanaged Humongous zeroing stack boundary, pointer-free/initializing Humongous card-dirtying guard in `HelixFullGC.c`, and 512-card `OldMergeCards` batches.
   - **Measured Quiet Benchmark Results**: `sjsonnet` 11-case geomean improved **`1.0476x → 1.0378x`** (5/11 cases faster than Commix: `rw/kube-prometheus 0.999x`, `rw/loki 0.972x`, `rw/tempo 0.983x`, `perf/realistic2 0.956x`, `go/comparison2 0.979x`; `STWmax 0.119–0.772 ms`, `0` Full GC); `http4s` `16M..8G` `0.245–0.865 ms` STW (`4G TTSPmx 0.199 ms` vs `0.846 ms`, `12G WrkMax 0.156 ms / 32,852 RPS / p99 5.43 ms`, total warnings halved `32 → 14–16`).
   - *(Note on Go Oblets: Helix already implements superior card-aligned `HelixArraySliceQueue` binary strip-mining in Wave 1 without mixing interior pointers into object work queues, avoiding co-running Young/Old forwarding-rewrite ambiguity.)*

### 2B.2+ Formal Verification Hardening (`chore(formal)` — COMPLETED)
Closed the remaining refinement gap between models and production C/SIMD code on `feat/helix-gc` (keeping `opt -passes='verify<safepoint-ir>'` and Z3 `.eh_frame` CFI×StackMap cleanly scoped under `helix-directbc` in Helix 2.0 Horizon):
1. **GenMC #20 `termination_rendezvous_dpor.c` & Zero-Drift `HelixSpanRing.h` Direct Inclusion**: added `#ifndef`-overridable power-of-2 capacity macros to `HelixSpanRing.h`, mounted production headers into `scripts/check-helix-genmc.sh`, upgraded GenMC #19 (`span_ring_spmc_dpor.c`) to directly `#include "HelixSpanRing.h"` (delayed spill, owner-vs-thief `CAS(head)`, wraparound, overflow, Dekker `spanWorkMask`), and added GenMC #20 (`termination_rendezvous_dpor.c`, directly `#include`ing `HelixSpanRing.h`) verifying multi-queue `oldMarkWorkingWorkers` / `youngEvacWorkingWorkers` termination handshake + relaxed-visibility Gate A2 under BOTH RC11 & ARMv8 (**20/20 kernels**).
2. **CBMC #5 `cbmc_simd_bitmap_refs_harness.c` (Shift=3 & Shift=4)**: bit-precise proofs directly over production `HelixSimd.h` (AVX2/SSE2 32-bit & 64-bit signed-bias vs unsigned range equivalence, `SpanPopcount16` exact range & NEON/AVX2 byte-lane non-overflow, `FilterHeapRefs16Compressed` decode parity), `HelixBitmap.h` (63→64 / 127→128 word-boundary bit scans with zero shift UB), `HelixCompressedRefs.h` (Shift=3 8B & Shift=4 16B full-range heap/static round-trip & tag disjointness), and `objectHeader.h`/`HelixObject.h` 29-bit `lockWord` identity-hash × `0b11` forwarding-tag orthogonality (**5 harnesses / 6 proof runs**).
3. **True 128-bit NEON `LDR Q0` + Concurrent Non-STW Mixed-Size `herd7` Litmus Pairs & `REQUIRE_ALL_FORMAL=1`**: upgraded `card_1b_offset_16b_neon_{broken,ok}.litmus` to real 128-bit NEON `LDR Q0,[X1]` + `MOV X5,V0.D[1]` under `herd7 -variant mixed -variant neon`, added non-STW concurrent 1B `STRB` × adjacent 1B `CASAB(0→2)` + 8B `LDR X` (forbidding all `byte+0 != 1` states `0/2/512/514`) and 32-bit compressed adjacent 4B `CASAL W` × `STLR W` + 8B `LDAR X` litmus pairs (**10/10 models: 5 negative `Sometimes` / 5 positive `Never`**), and added strict `0`/`1`-validated `REQUIRE_ALL_FORMAL=1` fail-closed enforcement + opam `herd7` PATH append in `scripts/check-helix-formal.sh` and all standalone Layer-6/7 gate scripts.
4. **Later-Wave Formal Additions**: `Alive2 (alive-tv)` on `HelixCompressedLowering` IR templates + TLA+ Trace Validation via `HelixTrace` + Lean4/TLA+ Wave 1–2B sync + `litmus7` silicon runs (Wave 2B.3/3.1), and `ESBMC --bitwuzla --floatbv --32/--64` + `Dartagnan` RISC-V RVWMO (pre-Wave 3.2).

### 2B.3 Data-Gated Logical Super-Region Coalescing (`4×/8×`) & 32–128 GB Polish
- **Data Gate (Mandatory Prerequisite — Invariant #12)**: First profile `(regionSize/2, 2*regionSize]` internal fragmentation RSS waste across `sjsonnet`, `scalafmt`, `http4s`, and `actor_vt`. **ONLY** implement 4× Medium Super-Region if measured waste is `>= 3%` RSS; otherwise cut Medium Super-Region entirely and ship ONLY zero-coupling `FREE`-region 2 MiB THP coalescing + 32–128 GB polish.
- **4×/8× Logical Super-Region** *(conditional on `>= 3%` RSS waste gate above)* (`HELIX_REGION_FLAG_SUPER_HEAD` / `SUPER_CONT`, preserving `sizeof(HelixRegion) == 64` and 2-inst O(1) `csetTable` lookup):
  - Medium Super-Region (`4×` contiguous regions) packs `(regionSize/2, 2*regionSize]` objects bump-pointer style (~90% density vs ~40% Humongous waste) and splits cleanly back to base `FREE` regions on reclaim. **Mandatory Consistency & LAFF Constraints**:
    1. *Atomic Super-Region Grouping & Pinning*: whenever objects can span base-region boundaries inside a 4× Medium Super-Region, `SUPER_HEAD..SUPER_CONT` MUST participate in `HelixGrouping` and `cyclePinned`/`csetTable` as a single atomic 4-region unit (pinning any constituent base region propagates `cyclePinned` to all 4 constituent regions; evacuation moves the whole 4-region unit together into a fresh 4× Super-Region or Humongous slot);
    2. *LAFF Low-Address Allocation*: 4× contiguous free-run allocation searches `freeHotBitmap` → `freeColdBitmap` bottom-up (strictly obeying Invariant #7 so long-lived Super-Regions never pin `committedRegions - 4` and block `HelixHeap_TryShrinkTail`).
  - 2 MiB THP-aligned buddy coalescing (`4×`/`8×` base regions) for `MADV_HUGEPAGE` / `MADV_COLLAPSE` / `MADV_DONTNEED`;
  - Multi-region batch claim (`2×`/`4×`) for high-throughput pools under contention.
- **32–128 GB & OS Observability Polish**:
  - Parallel Old metadata pre-clear BEFORE raising `youngGcBlocked = true`;
  - `HelixHeap_ChooseRegionShift` `>= 16 GiB` auto-granularity;
  - Windows incremental metadata `memoryCommit`;
  - macOS `VM_MAKE_TAG(247/248)` heap vs metadata VMA tagging (`vmmap` visibility).

---

## Wave 3 — Multi-Seed Randomized GC Fuzzing & True 32-bit Helix GC Support (CONFIRM SOTA BEFORE EACH SUB-WAVE)

### 3.1 Multi-Seed Memory-Safe Randomized GC Parameter Fuzzing
- Run `./bench/helix/suites/fuzz.py` across multiple deterministic seeds (`--seed 20261223`, `20261224`, `20261225`, etc., auto-capped `<= min(45% RAM, 7 GiB)`) with `GC_HELIX_CHECKMARK=1` enabled on dedicated soundness-verification passes (automatically exempting Final-Mark `< 1.0 ms` latency assertions during checkmark passes while enforcing `< 1.0 ms` on standard `GC_HELIX_CHECKMARK=0` fuzz/benchmark passes).
- Fix every exposed boundary bug, add C regressions, pass `VALIDATION.md` + dual review, commit MMR & push to `fork/feat/helix-gc`.

### 3.2 Final Milestone (LAST) — True 32-bit Helix GC Support (`UINTPTR_MAX == UINT32_MAX`)
- Port Helix GC cleanly to 32-bit targets alongside 64-bit:
  - Remove 64-bit-only exclusion guards where 32-bit is supported; disable compressed references automatically on 32-bit (`CompressedReferences.shiftFor` already returns `None`);
  - Handle 32-bit object headers (`sizeof(uintptr_t) == 4`), 4B/8B granule & forwarding-tag math (`0x3` tag with `>= 8B` alignment), `size_t` / `uint64_t` overflow guards, and atomic 32/64-bit bitmap/cursor width;
  - **Async-Signal-Safe Lock-Free Atomics on 32-bit**: every epoch/flag/pointer touched inside POSIX signal safepoint handlers (`HelixSynchronizer`) MUST use `atomic_uintptr_t` / `atomic_uint32_t` with `_Static_assert(ATOMIC_POINTER_LOCK_FREE == 2)` (never `_Atomic(uint64_t)` on signal paths, avoiding `libatomic` spinlock emulation deadlocks on `i386`/`armv7`/`riscv32`);
  - Pass full C test suite inside `i386/alpine` Linux Docker + all 8-target 32-bit audits (`i386-linux`, `i686-windows-msvc/mingw32`, `armv7k`/`arm64_32-apple-watchos`, `arm`, `riscv32`, `wasm32`) + `VALIDATION.md` + Stage 1 dual review, commit MMR & push to `fork/feat/helix-gc`.

---

## Helix 2.0 Horizon (Post-First-PR Closed-World Differentiators & `helix-directbc` Convergence — Tracked, Not In Current PR Scope)

1. **`helix-directbc` Precise-Stack Last Mile (Convergence Milestones — Strictly Isolated from First `feat/helix-gc` PR)**:
   - *Completed on `origin/helix-directbc`*: `.eh_frame`/CFI callee-saved register (`calleeSavedSlot[32]`) extractor, `delimcc` resume CSR write-back, `SFS_LOOKUP_C_TRANSITION` C-transition frame bridge, and Stage 1 (`HelixRoots.c` macro-gated precise active-thread scan);
   - *Remaining Convergence Milestones* (using versionless GC-agnostic upstream names `StackFrameSlice`, `ReferenceMap`, `StackMapAdapter`, and `HelixOptimizer.cpp` / `HelixOptimizerPass` / `libHelixOptimizer.so`):
     - Stage 2: wire `StackFrameSlice` / `ReferenceMap` / `StackMapAdapter` into `delimcc_oneshot.c` & `delimcc_multishot.c` so parked virtual threads achieve `0` pinned regions AND re-enable stack-allocated `Op.Lambda` when `delimcc_oneshot` is linked;
     - Wire `HelixRoots_RelocatePreciseRootSlotsSTW` into `HelixFullGC.c` & `HelixStwRoots.c` (aligning the 9-arg `helix_evacuateObjectImpl` signature at merge time) and retire resident `allocBitmap` (1.56% heap) materialization on precise-only paths;
     - Disable `GCHelixPinRefReg` under precise `POST_OPT_SP` mode so LLVM tracks narrow/compressed slots directly (`REFMAP_FLAG_NARROW_SLOTS`);
     - Package `HelixOptimizer.cpp` / `HelixOptimizerPass` (`libHelixOptimizer.so`) as a self-contained in-repo Bitcode pass or auto-built LLVM 16–20 plugin (no hardcoded external `.so` path);
     - Add compiler/binary formal gates strictly on `helix-directbc`: LLVM `opt -passes='verify<safepoint-ir>'` on emitted bitcode + Z3 `.eh_frame` CFI×StackMap binary verifier.
2. **Closed-World Interflow AOT Pretenuring & PGO Devirtualization**: extend `AllocImmortal` analysis to route allocations proven to escape directly into global singletons / long-lived caches straight into Old TLAB (skipping Survivor copies and card-table churn), and pair upstream `#5847` NIR `Sealed` metadata with Clang PGO to narrow C2's speculative-inlining gap.
3. **Chez `space-pure` Immutable Pointer-Bearing Old Segregation (`HELIX_REGION_FLAG_PURE`)**: segregate deeply immutable objects (case classes with `val`-only fields, immutable `List`/trees) into write-barrier-free Old regions (skipped in all card-scan phases after promotion).
4. **Linear-Time Ephemerons (Chez-Style Per-Segment Trigger Chains)**: $O(1)$ wake-up chains attached to target key segments for zero-leak weak caches without $O(N^2)$ fixed-point rescans.
5. **Dual-Arch Concurrent Stack Watermark (`x86_64` + `AArch64`) & Thread-Local Handshakes**: arm per-thread return barriers in `< 50 µs` STW and relocate stack frames concurrently outside STW (plus `kNative`/`Unmanaged` frozen-stack pre-scan and single-thread handshakes).
6. **Promotion-Time Concurrent String Deduplication (`GC_HELIX_STRING_DEDUP` opt-in)**: deduplicate immutable `String.value` `byte[]` via a lock-free weak table only at Old-Gen promotion time (zero mutator barrier tax, zero age-0 overhead).
7. **Indirect Off-Heap FFI Handle Table (`StableRef` / `GCHandle`, Kotlin/Native-inspired)**: allocate fixed off-heap `void **` handle slots updated in-place by GC during evacuation so async C FFI callbacks achieve 0 permanently pinned heap regions.
8. **Hardware Specialization & Multi-Socket NUMA Region Striping**: ARM64 TBI top-byte fast-path barrier filtering and multi-socket physical NUMA per-node free bitmaps (`mbind`/first-touch).
9. **Two-Tier Thread-Local Explicit Pinner (Go BSD-3-Clause `runtime.Pinner` Inspired)**: single-pin fast path via `pinBitmap` + reentrant thread-local cached `pinCounter` + same-region batched Unpin for future Scala Native `Zone` / `@extern` scoped temporary pinning without permanent region lock-in.

# Helix GC & Statepoint Optimization Roadmap

This file is intentionally separate from `HelixStatepointPlugin.cpp` so the statepoint lowering pass stays strictly focused on **correctness invariants** (matching upstream LLVM `RewriteStatepointsForGC.cpp` and `StatepointLowering.cpp`). All optimization code belongs in `HelixOptimizer.cpp` (`libHelixOptimizer.so`).

## Strategic Priorities
1. **Bitcode optimization first**: smaller `.bc` / IR, fewer redundant statepoints, relocates, barriers, and GC-state loads, leaner native binary, faster LLVM compile time, and higher runtime throughput.
2. **Virtual threads / `StackFrameSlice` readiness**: keep stackmap/statepoint metadata compact and self-contained so heap-allocated `StackFrameSlice` / continuation frame copying can be layered on top cleanly.

## License Hygiene (Scala Native is Apache-2.0)

| Repository | License | Usage Policy in `HelixOptimizer.cpp` |
| --- | --- | --- |
| `llvm/llvm-project` | `Apache-2.0 WITH LLVM-exception` | Permissive — compatible to adapt closely |
| `JuliaLang/julia` | `MIT` | Permissive — compatible to adapt closely |
| `dotnet/runtime` | `MIT` | Permissive — compatible to adapt closely |
| `mmtk/mmtk-core` | `MIT OR Apache-2.0` | Permissive — compatible to adapt closely |
| `golang/go` | `BSD-3-Clause` | Permissive — compatible to adapt closely |
| `openjdk/jdk` (ZGC / Shenandoah) | `GPL-2.0 WITH Classpath-exception-2.0` | **DO NOT copy source code** — clean-room reimplementation of high-level compiler ideas/invariants only |
| `oracle/graal` | `GPL-2.0 WITH Classpath-exception-2.0` | **DO NOT copy source code** — clean-room reimplementation of high-level compiler ideas/invariants only |

## Reference Commits Audited (Read-Only)
- `llvm/llvm-project@main` (`86f6d8898640`, also checked `add21585055686201e1e3a82d21efcdce7e4fcf2`): `RewriteStatepointsForGC.cpp`, `StatepointLowering.cpp`, `FixupStatepointCallerSaved.cpp`
- `JuliaLang/julia@master` (`cd59d46d14f8`, also checked `f7469540746d3bb1cbdc045d0a3d2617994ee06e`): `src/llvm-late-gc-lowering.cpp`
- `openjdk/jdk@master` (`d686f9ca1824`, idea-only):
  - `src/hotspot/share/gc/z/zBarrier.inline.hpp`
  - `zBarrierSetC2.cpp` (L342–371, L480–552, L308–324)
  - `shenandoahBarrierSetC2.cpp` (L51–95, L205–306, L330–360, L443–509, L600–631, L913–948)
- `oracle/graal@master` (`4314b2349007`, idea-only):
  - `CodeReferenceMapEncoder.java` (L42–134)
  - `StoredContinuationAccess.java` (L80–274)
- `dotnet/runtime@main` (`68aaa7664959`; earlier `9ab2f025191d`):
  - `gcinfo.cpp` (L227–262, L277–356)
  - `lower.cpp` (L11680–11727)
  - `gcinfoencoder.cpp` (L533–554, L1975–2079)
- `mmtk/mmtk-core@master` (`44443d7b2301`): `bumpallocator.rs`, `barriers.rs`
- `golang/go@master` (`e580d345730f`): Green Tea GC (`src/internal/runtime/gc`, `src/runtime`)

## Phase 1 `HelixOptimizer.cpp` Benchmark Results (Verified)

Run on `http4s_grpc_bench` `0.bc` (`6.6M`, 8,587 fns) and `1.bc` (`8.7M`, 12,900 fns) chained directly after `libHelixStatepointPlugin.so` via `opt-16 -disable-verify -passes='default<O2>' -disable-output`:

| Metric | `0.bc` | `1.bc` | Combined | Finding |
| --- | ---: | ---: | ---: | --- |
| `HelixStatepointPlugin` statepoints | 52,801 | 77,375 | 130,176 | Baseline after `promoteRawAddrSpacePhis` |
| `HelixStatepointPlugin` relocates | 98,139 | 106,912 | 205,051 | `unwind_lp_used_skipped=0`, `non_dom_live=0` |
| `HelixOptimizer` `state_loads` | 17,843 | 21,642 | 39,485 | Fields: `0` (25,263), `1` (6,890), `8` (6,442), `3/4/7` (291) |
| `HelixOptimizer` `state_cse` | **0** | **0** | **0** | `same_bb_same_field_any=0`, `same_bb_same_field_nosp=0` — LLVM `-O2` already CSEs same-field loads; earlier 25.9% estimate conflated distinct fields (`field 0` vs `field 1` vs `field 8`) across safepoints |
| `HelixOptimizer` `dead_relocs_pruned` | **0** | **0** | **0** | All 205,051 `gc.relocate` instructions are genuinely live |
| `HelixOptimizer` `dead_gclive_nulled` | **0** | **0** | **0** | Zero dead `gc-live` operand-bundle chains found |
| `verifyFunction` failures | **0** | **0** | **0** | Clean across all 21,487 functions |

**Key takeaway**: LLVM's `default<O2>` already saturates intra-BB same-field `@scalanative_GC_helix_state` CSE, and `HelixStatepointPlugin` emits zero transitively dead `gc.relocate` chains. Further ROI must come from **barrier elision**, **load-barrier use analysis**, **cold-stub outlining**, and **compact stackmap encoding** (Phase 2 below).


## Phase 2 & Phase 3 `HelixOptimizer.cpp` Verified Results (`0.bc` + `1.bc`)

| Phase | Metric | `0.bc` | `1.bc` | Combined / Notes |
| --- | --- | ---: | ---: | --- |
| Phase 2 | `satb_total` | 4,488 | 4,972 | 9,460 |
| Phase 2 | `satb_elided_fresh` | 0 | 0 | 0 (41 sites in `0.bc` had intervening safepoints — skipped) |
| Phase 2 | `satb_elided_nonheap` | **28** | **258** | **286 (-3.0%)** |
| Phase 2 | `card_elided_null` | 0 | 0 | 0 |
| Phase 2 | `.o` delta (vs base `bc.o`) | `-148,024 B` | `-269,200 B` | **`-417,224 B` (`-407.4 KiB`)** |
| Phase 3 | `load_barriers_total` | 16,479 | 19,173 | 35,652 |
| Phase 3 | `lb_elided_nullcheck` | **4** | **8** | **12** |
| Phase 3 | `lb_elided_metadata` | 0 | 0 | 0 (`HelixCollector.c` overwrites word-0 header with forwarding pointer) |
| Phase 3 | `lb_elided_dup` | 0 | 0 | 0 |
| Phase 3 | `lb_skipped_fwd_unsafe` | **6** | **13** | **19** (explicitly protected) |
| Phase 3 | cumulative `.o` delta (vs base `bc.o`) | `-148,448 B` | `-269,712 B` | **`-418,160 B` (`-408.4 KiB`)** |
| All | `verifyFunction` failures | **0** | **0** | **0** across all 21,487 functions |

`http4s_grpc_bench` (`c=8`, 5s+15s, 2 rounds): Phase 3 passed **12/12 `err=0`** (`sanity` OK), beating Phase 2 across all 6 scenarios on the same toolchain.

## GC-Agnostic `StackFrameSlice` + `ReferenceMap` Module (Implemented)

Clean-room **Apache-2.0** standalone C module in `stack_frame_slice/`:
- `ReferenceMap.h` / `ReferenceMap.c`: zero-alloc ZigZag varint `(gap, refsCount)` RLE encoder & decoder with compressed/narrow ref flag (`REFMAP_FLAG_COMPRESSED`), derived pointer pairs `(baseOffset, derivedDelta)`, negative gap support, and `REFMAP_EMPTY_OFFSET = 0` sentinel.
- `StackFrameSlice.h` / `StackFrameSlice.c`: GC-agnostic slice header & lifecycle contract (works across Commix, Immix, and Helix via visitor callbacks `void *slotPtr`):
  - Does **not** zero payload before `ip` publish.
  - Explicit `atomic_thread_fence(memory_order_release)` (`STORE_STORE`) before publishing `ip`.
  - `StackFrameSlice_ShouldWalk` skips `NULL`, uninitialized (`ip == 0`), and `IMMUTABLE` slices.
  - `StackFrameSlice_AfterFill` marks mutable slices dirty while leaving `IMMUTABLE` slices untouched.
  - `StackFrameSlice_WalkRefs` supports both read-only scanning (Commix/Immix) and in-place pointer updating/relocation (Helix).
- `test_stack_frame_slice.c`: compiled & passed with `clang-16 -std=c11 -O2 -Wall -Wextra -Werror -fsanitize=address,undefined` (`ALL StackFrameSlice & ReferenceMap tests PASSED`).

### Measured `.llvm_stackmaps` Compression Benchmark (`0.bc.o`)

Parsed directly from real `.llvm_stackmaps` v3 (`5,725,944 B`, `7,658` functions, `50,162` safepoint records, `97,157` direct slots, `1,138` derived pairs; `18,187` empty = **`36.3%`**):

| Representation | Size | Compression vs `flat i32` | Compression vs `flat i64` |
| --- | ---: | ---: | ---: |
| Flat `int32_t` offset array | `397,732 B` (`388.4 KiB`) | `1.00×` | — |
| Flat `int64_t` offset array | `795,464 B` (`776.8 KiB`) | — | `1.00×` |
| `ReferenceMap` (no dedup) | **`141,775 B` (`138.5 KiB`)** | **`2.81×`** | **`5.61×`** |
| `ReferenceMap` (dedup pool, `1,500` unique) | **`11,746 B` (`11.5 KiB`)** | **`33.86×`** | **`67.72×`** |

Compared to the raw `.llvm_stackmaps` section (`5,725,944 B`), the deduplicated `ReferenceMap` pool payload is **`487.48×` smaller**.

## Measured Bitcode Opportunity Counts (`http4s_grpc_bench`: `0.bc` + `1.bc`)

| Opportunity | `0.bc` | `1.bc` | Combined | ROI / Notes |
| --- | ---: | ---: | ---: | --- |
| `@scalanative_GC_helix_state` field loads | 17,843 | 21,642 | 39,485 | `field 0`: 25,263; `field 1`: 6,890; `field 8`: 6,442; `3/4/7`: 291 |
| `@scalanative_GC_helix_satb_barrier` calls | 4,477 | 4,729 | 9,206 | Emitted inside cold diamond blocks (`icmp ne i8, 0` + `!prof !2`) |
| SATB barriers after fresh alloc (same BB, no SP/`invoke`) | 1,721 (38.4%) | 2,617 (55.3%) | **4,338 (47.1%)** | Upper-bound window; exact slot-origin proof needs dominator analysis across the cold diamond split |
| `@scalanative_GC_helix_load_barrier` calls | 16,765 | 19,281 | 36,046 | Prime target for null-check / length / vtable-only use elision |
| `@scalanative_GC_alloc_small` / `alloc_array` | 7,840 | 12,494 | 20,334 | Bump-allocator fast-path & fresh-alloc barrier elision anchors |
| `@scalanative_GC_yield` calls | 5,939 | 9,203 | 15,142 | Leaf/loop safepoint poll tuning |
| `@scalanative_GC_helix_pin` calls | 2 | 3 | 5 | Negligible in `http4s_grpc_bench` |

## Ranked Phase 2 Optimization Roadmap (`HelixOptimizer.cpp`)

1. **Fresh-Alloc & Non-Candidate Write-Barrier Elision**
   - Sources: Julia `ElideFreshWriteBarriers` (`MIT`, `src/llvm-late-gc-lowering.cpp` L1880–L1950); .NET `gcIsWriteBarrierCandidate` (`MIT`, `gcinfo.cpp` L227–262, L277–356 — skip barrier on non-ref/null/const/non-heap, unchecked on known heap); clean-room ideas from OpenJDK `zBarrierSetC2.cpp` (`refine_store` elides null stores) & `shenandoahBarrierSetC2.cpp` (`elide_dominated_barrier`).
   - **Hard invariants**:
     - Treat `invoke` as a safepoint barrier that terminates the fresh-alloc window.
     - **NEVER elide atomic CAS** barriers.
     - Handle Scala Native's cold diamond block split (`icmp ne i8, 0` + `!prof !2`) around `@scalanative_GC_helix_satb_barrier`.
2. **Load-Barrier Elision for Metadata-Only Uses** (`36,046` `load_barrier` calls)
   - Clean-room idea from OpenJDK `can_remove_load_barrier` (`zBarrierSetC2.cpp` L342–371, L480–552, L308–324): elide strong load barriers when all uses are strictly null-checks, array length loads, vtable/type-header reads, or uncommon traps.
3. **Cold Barrier Stub Separation (Excluded from Inline Cost)**
   - Clean-room idea from OpenJDK barrier stub lowering: keep slow-path barrier calls in cold/outlined blocks so hot callers stay compact and under LLVM's inline threshold.
4. **Julia `ColorRoots` (`MIT`, `src/llvm-late-gc-lowering.cpp` L1783+)**
   - Graph-color live GC root slots across non-overlapping safepoint intervals to shrink stack frames and stackmap density.
5. **Julia Fast-Path Early Exit (`MIT`, `runOnFunction` L2741–L2756)**
   - Skip full liveness/relocation setup when zero safepoints follow the first GC def.
6. **Compact Stackmap / ReferenceMap Encoding**
   - .NET `gcinfoencoder.cpp` (`MIT`, L533–554, L1975–2079): chunked `couldBeLive` + delta varint bitstream covering stack slots + CSR register roots.
   - GraalVM `CodeReferenceMapEncoder.java` (idea-only, L42–134): `(gap, refsCount)` ZigZag varint RLE + derived pointers + header `EMPTY_REFERENCE_MAP`.
7. **MMTk Unlogged-Bit Barriers & Go Green Tea GC Locality**
   - `mmtk/mmtk-core` (`MIT OR Apache-2.0`): `bumpallocator.rs` / `barriers.rs`.
   - `golang/go` (`BSD-3-Clause`): Green Tea GC small-object span/metadata locality.
8. **LLVM `restrict-statepoint-remat` Tuning** (`Apache-2.0 WITH LLVM-exception`)
   - Reference: https://github.com/llvm/llvm-project/pull/235107

## Virtual Threads / `StackFrameSlice` Readiness Design

To support heap-allocated `StackFrameSlice` / continuation stack-frame copying (clean-room contract informed by GraalVM `StoredContinuationAccess.java` L80–274 + compact `CodeReferenceMapEncoder.java` and .NET `gcinfoencoder.cpp`):

1. **Self-contained per-PC safepoint records**:
   - Every safepoint PC (including `invoke` return PCs and `landingpad token` unwind edges) maps to `(frame_size, num_live_slots, base_and_derived_slot_offsets[])` using 32-bit safe statepoint IDs (LLVM PR #85908).
   - No out-of-band side tables tied to OS thread IDs; a frozen `StackFrameSlice` must be scannable and copyable on any carrier thread.
2. **Base/derived pair preservation across chunk copy**:
   - Keep `derived = base + offset` representable directly from the stackmap record so freezing/thawing or relocating a chunk object recomputes derived pointers deterministically without pinning.
3. **`StackFrameSlice` publish/fill ordering contract** (clean-room invariants):
   - Do **not** zero chunk frames before publishing `ip`; issue a `STORE_STORE` fence before `setIP`.
   - Call `afterFill` dirtying when installing copied frames; skip image-heap/static chunks (`isInImageHeap`-equivalent).
   - Keep the reference-map decoder zero-alloc and always-inlined on the scan fast path.
4. **Cold-path unwinding & exception safety**:
   - `landingpad token` + `gc.relocate(lpToken, ...)` ensures exception unwind edges across a `StackFrameSlice` yield/park point carry exact live reference maps.
5. **Compact reference map encoding for chunk metadata**:
   - Use dense offset bitmaps / `(gap, refsCount)` ZigZag varint RLE / chunked `couldBeLive` bitstreams so GC scanning visits only live pointer slots in O(live words).
6. **Single-pass barrier / state check compatibility**:
   - Never carry loaded `@scalanative_GC_helix_state` values across safepoints (`call` / `invoke` / park yieldpoints), so carrier-thread migration after thawing a `StackFrameSlice` always reloads fresh GC state cleanly.

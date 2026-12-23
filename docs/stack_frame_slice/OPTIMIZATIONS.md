# Helix GC & Statepoint Optimization Roadmap

This file is intentionally separate from `HelixStatepointPlugin.cpp` so the statepoint lowering pass stays strictly focused on **correctness invariants** (matching upstream LLVM `RewriteStatepointsForGC.cpp` and `StatepointLowering.cpp`). All optimization code belongs in `HelixOptimizer.cpp` (`libHelixOptimizer.so`).

## Strategic Priorities
1. **Bitcode optimization first**: smaller `.bc` / IR, fewer redundant statepoints, relocates, barriers, and GC-state loads, leaner native binary, faster LLVM compile time, and higher runtime throughput.
2. **Virtual threads / `StackFrameSlice` readiness**: keep stackmap/statepoint metadata compact and self-contained so heap-allocated `StackFrameSlice` / continuation frame copying can be layered on top cleanly.

## License Hygiene (Scala Native is Apache-2.0)

| Source | License | Usage Policy |
| --- | --- | --- |
| `llvm/llvm-project` | `Apache-2.0 WITH LLVM-exception` | Permissive — compatible to adapt closely |
| `JuliaLang/julia` | `MIT` | Permissive — compatible to adapt closely |
| `dotnet/runtime` | `MIT` | Permissive — compatible to adapt closely |
| `mmtk/mmtk-core` | `MIT OR Apache-2.0` | Permissive — compatible to adapt closely |
| `golang/go` | `BSD-3-Clause` | Permissive — compatible to adapt closely |
| General CS algorithms (ZigZag/LEB128 varint RLE, release-acquire publish, 3-step base/derived relativization) | Public techniques / specs | Clean-room Apache-2.0 implementation only |

No copyleft (GPL/LGPL/GPLv2+CE) source code or line-level mappings are referenced or included in this repository.

## Permissive Reference Commits Audited (Read-Only)
- `llvm/llvm-project@main` (`86f6d8898640`, also checked `add21585055686201e1e3a82d21efcdce7e4fcf2`): `RewriteStatepointsForGC.cpp`, `StatepointLowering.cpp`, `FixupStatepointCallerSaved.cpp`
- `JuliaLang/julia@master` (`cd59d46d14f8`, also checked `f7469540746d3bb1cbdc045d0a3d2617994ee06e`): `src/llvm-late-gc-lowering.cpp`
- `dotnet/runtime@main` (`68aaa7664959`; earlier `9ab2f025191d`): `gcinfo.cpp`, `lower.cpp`, `gcinfoencoder.cpp`
- `mmtk/mmtk-core@master` (`44443d7b2301`): `bumpallocator.rs`, `barriers.rs`
- `golang/go@master` (`e580d345730f`): Green Tea GC (`src/internal/runtime/gc`, `src/runtime`)

## Phase 1 `HelixOptimizer.cpp` Benchmark Results (Verified)

Run on `http4s_grpc_bench` `0.bc` (`6.6M`, 8,587 fns) and `1.bc` (`8.7M`, 12,900 fns) chained directly after `libHelixStatepointPlugin.so` via `opt-16 -disable-verify -passes='default<O2>' -disable-output`:

| Metric | `0.bc` | `1.bc` | Combined | Finding |
| --- | ---: | ---: | ---: | --- |
| `HelixStatepointPlugin` statepoints | 52,801 | 77,375 | 130,176 | Baseline after `promoteRawAddrSpacePhis` |
| `HelixStatepointPlugin` relocates | 98,139 | 106,912 | 205,051 | `unwind_lp_used_skipped=0`, `non_dom_live=0` |
| `HelixOptimizer` `state_loads` | 17,843 | 21,642 | 39,485 | Fields: `0` (25,263), `1` (6,890), `8` (6,442), `3/4/7` (291) |
| `HelixOptimizer` `state_cse` | **0** | **0** | **0** | `same_bb_same_field_any=0`, `same_bb_same_field_nosp=0` — LLVM `-O2` already CSEs same-field loads |
| `HelixOptimizer` `dead_relocs_pruned` | **0** | **0** | **0** | All 205,051 `gc.relocate` instructions are genuinely live |
| `HelixOptimizer` `dead_gclive_nulled` | **0** | **0** | **0** | Zero dead `gc-live` operand-bundle chains found |
| `verifyFunction` failures | **0** | **0** | **0** | Clean across all 21,487 functions |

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

## GC-Agnostic `StackFrameSlice` + `ReferenceMap` Module (Hardened)

Clean-room **Apache-2.0** standalone C module in `docs/stack_frame_slice/`:
- `ReferenceMap.h` / `ReferenceMap.c`: zero-alloc canonical ZigZag varint `(gap, refsCount)` RLE encoder & decoder:
  - Sentinels: `REFMAP_EMPTY_OFFSET = UINT32_MAX`, `REFMAP_LOOKUP_UNKNOWN = UINT32_MAX - 1U` (offset `0` is a valid pool entry).
  - Hard DoS bound: `REFMAP_MAX_SLOTS = 65536U` enforced per-run and cumulatively in both Encode and Walk.
  - Strict disjoint encoding: monotonic non-overlapping direct runs (`gap >= 0` after run 0), every `derived[i].baseOffset` present in direct `runs[]`, `derivedDelta != 0`, no derived overlap with direct or other derived slots.
  - Alignment & wraparound checks on `frameBase`, `baseOffset`, `derivedOffset`, and `frameSizeBytes > UINTPTR_MAX - frameBase`.
  - `REFMAP_FLAG_COMPRESSED | REFMAP_FLAG_HAS_DERIVED` explicitly rejected (`REFMAP_ERR_FORMAT`).
  - Zero-alloc 3-step in-place relativization in relocate mode (`derivedVisitor != NULL`) using `memcpy` and wrapping `uintptr_t` arithmetic; read-only scan mode (`derivedVisitor == NULL`) never mutates frame memory.
  - Canonical varint enforcement (rejects overlong trailing `0x00`), `runCount == 0` rejection, `HAS_DERIVED` with `derivedCount == 0` rejection, `*outBytesWritten = 0` on every Encode error.
- `StackFrameSlice.h` / `StackFrameSlice.c`: portable atomics across C11 `_Atomic`, C++17 `<atomic>`, C99 `__atomic_*`, and MSVC fallback:
  - `StackFrameSlice_Init`: explicit atomic stores; does not zero payload before `ip` publish.
  - `StackFrameSlice_BeginFill`: release-stores `ip = 0` before payload overwrite.
  - `StackFrameSlice_PublishIP`: single release store of `ip` (no redundant release fence).
  - `StackFrameSlice_AfterFill`: marks mutable slices `DIRTY`; leaves `IMMUTABLE` untouched.
  - `StackFrameSlice_ConsumeDirty`: atomic `acq_rel` fetch-and-clear of `DIRTY`.
  - `load_walkable_ip`: acquire-reads `ip` **first**, then acquire-reads `flags`.
  - `StackFrameSlice_WalkRefs`: distinguishes `REFMAP_EMPTY_OFFSET` (`REFMAP_OK`) from `REFMAP_LOOKUP_UNKNOWN` (`REFMAP_ERR_NOT_FOUND`).
- Verified across C99 strict (`-Wall -Wextra -Werror -Wpedantic -Wconversion -Wshadow`), C++17 header compile, C11 strict + ASan/UBSan, and C11 multi-threaded TSan stress.

### Measured `.llvm_stackmaps` Benchmark (`0.bc.o`)

Parsed directly from real `.llvm_stackmaps` v3 (`5,725,944 B`, `7,658` functions, `50,162` safepoint records, `30,550` non-empty, `19,612` empty = **`39.1%`**, `89,466` stack-indirect direct slots in `[0, 65536)`):

| Representation | Size | B/sp | Notes |
| --- | ---: | ---: | --- |
| Raw `.llvm_stackmaps` v3 | `5,725,944 B` | `114.15` | Full LLVM section |
| Flat `int64_t` offset array | `715,728 B` | `14.27` | Direct slots only |
| Flat `int32_t` offset array | `357,864 B` | `7.13` | Direct slots only |
| `ReferenceMap` raw pool | `131,638 B` | `2.62` | `2.72×` vs `flat i32` |
| `ReferenceMap` dedup pool (`1,181` unique) | **`8,887 B`** | **`0.18`** | `40.27×` vs `flat i32`, `80.54×` vs `flat i64` |
| PC → `mapOffset` index (`8B/rec`, relPC + off) | `401,296 B` | `8.00` | Combined with dedup pool: **`410,183 B`** (`8.18 B/sp`, `13.96×` vs raw) |
| PC → `mapOffset` index (`12B/rec`, u64 PC + off) | `601,944 B` | `12.00` | Combined with dedup pool: **`610,831 B`** (`12.18 B/sp`, `9.37×` vs raw) |

*Reconciliation note*: An earlier run reported `11,746 B` (`1,500` unique, `97,157` direct slots, `1,138` derived pairs) because it counted derived entries inside the deduped pool without filtering to strictly aligned stack-indirect base slots in `[0, 65536)`. The `8,887 B` pool figure above reflects direct stack-indirect slots only, and the table explicitly adds PC → `mapOffset` index overhead.

Throughput (`100 iters × 50,162 all / 30,550 non-empty SPs`, exact slot count `8,946,600` & return-code assertions enabled):
- `flat int32` scan (signed `intptr_t` offset): **`5.86 ns/all-sp`** (`9.61 ns/nonempty`)
- `ReferenceMap` raw scan: **`23.73 ns/all-sp`** (`38.96 ns/nonempty`)
- `ReferenceMap` dedup scan: **`23.77 ns/all-sp`** (`39.04 ns/nonempty`)
- `ReferenceMap` dedup relocate: **`22.87 ns/all-sp`** (`37.55 ns/nonempty`)
- `StackFrameSlice_WalkRefs`: **`24.60 ns/all-sp`** (`40.39 ns/nonempty`)
- Derived 3-step in-place relocate (1 run + 3 derived pairs incl. one-past-the-end, `200k` iters): **`122.48 ns/sp`**

## Upstream Integration Contract (Follow-Up Items)

These hooks remain intentionally outside the standalone codec so upstream runtime files stay lean:
1. **Multi-frame walking**: iterate consecutive frames inside one contiguous slice payload using per-frame return PC and frame size (from `StackFrameSliceLookupFn` or stackmap metadata).
2. **Callee-saved register (CSR) roots**: record live CSR register roots alongside stack-slot offsets in the frame epilogue/yield stub and spill/restore them on park/resume.
3. **Self-relative slice header pointers**: replace raw `frameBase` / `parent` pointers with signed relative offsets if a slice object itself can be relocated by a moving GC.
4. **Frame-pointer (FP) chain unwinding hook**: walk native caller frames via saved FP chains and map `REFMAP_LOOKUP_UNKNOWN` frames to conservative fallback or explicit C/FFI transition records.

## Ranked Optimization Roadmap (`HelixOptimizer.cpp`)
1. **Fresh-Alloc & Non-Candidate Write-Barrier Elision**: Julia `ElideFreshWriteBarriers` (`MIT`), .NET `gcIsWriteBarrierCandidate` (`MIT`). Hard invariants: `invoke` terminates fresh-alloc window; never elide atomic CAS barriers; handle cold diamond blocks.
2. **Load-Barrier Elision for Metadata-Only Uses**: null-check-only safe when forwarding pointers are non-null; protect word-0 metadata reads when evacuation overwrites word 0 with a forwarding pointer.
3. **Cold Barrier Stub Separation**: keep slow-path barrier calls in cold/outlined blocks so hot callers remain compact and inlinable.
4. **Julia `ColorRoots` (`MIT`)**: graph-color live GC root slots across non-overlapping safepoint intervals.
5. **Julia Fast-Path Early Exit (`MIT`)**: skip full liveness/relocation setup when zero safepoints follow the first GC def.
6. **Compact Stackmap / ReferenceMap Encoding**: .NET `gcinfoencoder.cpp` (`MIT`) chunked `couldBeLive` + delta varint bitstream, plus standalone `ReferenceMap`.
7. **MMTk Unlogged-Bit Barriers & Go Green Tea GC Locality**: `mmtk/mmtk-core` (`MIT OR Apache-2.0`), `golang/go` (`BSD-3-Clause`).
8. **LLVM `restrict-statepoint-remat` Tuning** (`Apache-2.0 WITH LLVM-exception`): https://github.com/llvm/llvm-project/pull/235107

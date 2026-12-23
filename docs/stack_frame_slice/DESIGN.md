# ReferenceMap v2 & StackFrameSlice v2 Design

License: **Apache-2.0** (100% clean-room implementation).

## Reference Sources & License Hygiene

| Source | License | Usage |
| --- | --- | --- |
| `llvm/llvm-project` | `Apache-2.0 WITH LLVM-exception` | Stackmap v3 / statepoint base-derived semantics |
| `dotnet/runtime` | `MIT` | Chunked delta varint & register-root encoding ideas |
| `JuliaLang/julia` | `MIT` | GC root lowering / write-barrier elision context |
| `mmtk/mmtk-core` | `MIT OR Apache-2.0` | Collector-agnostic barrier & scanning interface |
| `golang/go` | `BSD-3-Clause` | Small-object span locality context |
| Public CS algorithms | Public specs | Canonical LEB128, ZigZag encoding, 3-step relativization, release-acquire state machine |

No copyleft (GPL/LGPL/GPLv2+CE) code or line-level mappings are used or cited.

## 1. Portability Layer (`SlicePortability.h`)
- Public headers avoid bare `_Atomic` and `<stdatomic.h>` so C99, C11, and C++17 share an identical struct ABI.
- Provides `SFS_LOAD_ACQUIRE`, `SFS_LOAD_RELAXED`, `SFS_STORE_RELEASE`, `SFS_STORE_RELAXED`, `SFS_FETCH_OR_ACQ_REL`, `SFS_FETCH_AND_ACQ_REL`, `SFS_CAS_ACQ_REL`, `SFS_CPU_PAUSE`, `SFS_StripCodePtr` (AArch64 PAC/TBI tag stripping), and strict-aliasing-safe `memcpy` slot accessors (`SFS_LoadPtrSlot`, `SFS_StorePtrSlot`, `SFS_LoadNarrowSlot`, `SFS_StoreNarrowSlot`).

## 2. Canonical ReferenceMap v2 (`ReferenceMap.{h,c}`)
- **Sentinels & limits**: `REFMAP_EMPTY_OFFSET = 0xFFFFFFFFU`, `REFMAP_UNKNOWN_OFFSET = 0xFFFFFFFEU`, `REFMAP_MAX_TABLE_SIZE = 0x7FFFFFFFU`, `REFMAP_MAX_SLOTS = 65536U`, `REFMAP_MAX_DERIVED = 4096U`, `REFMAP_MAX_CSR_REGS = 16U`. Offset `0` is a valid pool entry.
- **Flags**: `REFMAP_FLAG_NARROW_SLOTS (0x01)` (mutually exclusive with `HAS_REG_ROOTS` and `HAS_DERIVED`), `REFMAP_FLAG_HAS_REG_ROOTS (0x02)`, `REFMAP_FLAG_HAS_DERIVED (0x04)`.
- **Minimal canonical LEB128 wire format**:
  - Run `0` encodes `(zigzag_i32(startSlot), countMinus1)`; runs `i > 0` encode `(gapMinus1, countMinus1)`.
  - `directRegMask` (16-bit mask) encodes callee-saved register (CSR) roots.
  - `derivedStack[]` encodes strictly monotonic derived slots (`firstSlot` / `slotGapMinus1`, `baseDirectIdx < |D|`).
  - `derivedRegs[]` encodes one `baseDirectIdx < |D|` per set bit in `derivedRegMask` (`directRegMask & derivedRegMask == 0`).
  - Rejects non-canonical overlong varints (e.g. `[0x81, 0x00]`).
- **Transactional 4-phase walk**:
  - **Phase 0**: zero-side-effect pre-validation of table bounds, sentinels, alignment, `uintptr_t` wraparound, `regSaveAddrs`, O(1)-space streaming `D ∩ V == ∅` check, and stack cache of up to 64 direct slot addresses (streaming fallback above 64).
  - **Phase 1** (`REFMAP_WALK_RELOCATE` + `HAS_DERIVED`): `*derived = oldDerived - oldBase` using wrapping `uintptr_t` math via `memcpy`.
  - **Phase 2**: invoke `slotVisitor` over all direct roots `D` (stack runs, then CSR regs).
  - **Phase 3** (`HAS_DERIVED`): in `RELOCATE` mode restore `*derived = newBase + delta`, then invoke optional `derivedObserver`. In `SCAN_ONLY` mode frame memory is never mutated.
- **Zero-malloc normalization**: `ReferenceMap_NormalizeAndEncode` sorts/deduplicates stack slots, auto-inserts missing derived base slots into `D`, and encodes using caller-provided `scratchBuf`.

## 3. StackFrameSlice v2 (`StackFrameSlice.{h,c}`)
- **Atomic state machine** (low 2 bits of `flags`): `SFS_STATE_UNPUBLISHED (0)`, `SFS_STATE_PUBLISHED (1)`, `SFS_STATE_GC_BUSY (2)`, `SFS_STATE_MODIFYING (3)`, paired with `SFS_FLAG_IMMUTABLE (0x04)`, `SFS_FLAG_DIRTY (0x08)`, `SFS_FLAG_INLINE_PAYLOAD (0x10)`.
- **Self-relative payload**: `intptr_t payloadRef` allows relocating a heap-allocated slice header together with its payload without fixing up an internal base pointer; `void *parentSliceObj` is visited via `StackFrameSlice_VisitHeaderRefs`.
- **Acquire ordering**: `load_walkable_ip` acquire-loads `flags` **first**, then acquire-loads `ip`.
- **Multi-frame unwinding**: `StackFrameSlice_ScanChainSTW`, `StackFrameSlice_RelocateChainSTW`, and `StackFrameSlice_WalkChainConcurrent` strip return PCs via `SFS_StripCodePtr`, advance `curSp` by `callerSpDeltaBytes`, redirect CSR save addresses per caller frame, invoke `fallbackFn` on `SFS_LOOKUP_UNKNOWN`, and enforce strict forward-progress (`callerSpDeltaBytes == 0 || < frameSizeBytes || > sliceEnd - curSp`, `framesWalked < SFS_MAX_FRAMES_PER_SLICE`).

## 4. Three-GC & Dual-Continuation Integration Contract

| Component | Commix (Mark-Region, Non-Moving) | Immix (Mark-Region, Optional Defrag) | Helix (Concurrent Copying) |
| --- | --- | --- | --- |
| Walk Mode | `REFMAP_WALK_SCAN_ONLY` | `SCAN_ONLY` (mark) / `RELOCATE` (defrag) | `REFMAP_WALK_RELOCATE` |
| Entrypoint | `ScanChainSTW` | `ScanChainSTW` / `RelocateChainSTW` | `ScanChainSTW` / `RelocateChainSTW` (root phase) / `WalkChainConcurrent` |
| `writeBarrierFn` | Optional / none | Card mark if `parentSliceObj` old→young | SATB / card barrier on `parentSliceObj` |
| `parentSliceObj` | Visited via `VisitHeaderRefs` | Visited via `VisitHeaderRefs` | Visited & relocated via `VisitHeaderRefs` |
| Derived Pointers | Never mutated; base always in `D` | 3-step relativization during defrag | 3-step relativization on evac/reloc |
| Delimited / Virtual-Thread Continuations | Same slice header + `SFS_FLAG_DIRTY` | Same slice header + `SFS_FLAG_DIRTY` | Same slice header + `BeginModify`/`CommitModified` (and racing-safe `Publish`) |
| Unknown C/FFI Tail Frame | `fallbackFn` conservative scan | `fallbackFn` conservative scan (pin) | `fallbackFn` conservative pin or reject |

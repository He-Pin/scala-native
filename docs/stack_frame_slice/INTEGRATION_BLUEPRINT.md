# Virtual-Thread / `StackFrameSlice v2` Integration Blueprint

Status: **Blueprint only — no runtime edits, no commits, no pushes.**
Base inspected: `scala-native-direct-bc` (`1802acfdf` / `5a90567ee`).

## Upstream Merge Isolation Strategy

To keep PRs/CRs small and future upstream merges painless, **do not inline large Helix-specific blocks** into upstream files (`delimcc_oneshot.c`, `delimcc_multishot.c`, `Lower.scala`). Instead, place the non-trivial logic in standalone files and keep only 1–3 line guarded hooks in upstream files:

| Standalone File | Layer | Responsibility |
| --- | --- | --- |
| `nativelib/src/main/resources/scala-native/gc/shared/stackslice/StackMapAdapter.{h,c}` | Shared / GC-agnostic | Parse `.llvm_stackmaps` v3 → deduplicated `ReferenceMap v2` pool + `SafepointFrameInfo` PC index |
| `nativelib/src/main/resources/scala-native/gc/shared/stackslice/StackSliceDelimccOneshot.{h,c}` | Shared / GC-agnostic | External dedicated-stack `StackFrameSlice` lifecycle (`park` / `capture` / `resume` / `scan`) + `StackMap_LookupWithSlide` bridge |
| `nativelib/src/main/resources/scala-native/gc/shared/stackslice/StackSliceDelimccMultishot.{h,c}` | Shared / GC-agnostic | `BlobArray`-backed `SFS_FLAG_INLINE_PAYLOAD` `StackFrameSlice` lifecycle so a moving GC may relocate the header + copied payload as one object |
| `tools/src/main/scala/scala/scalanative/codegen/HelixLambdaEscape.scala` | Compiler | Escape check ensuring no stack-allocated `Op.Lambda` escapes across a `suspend` or `boundary` call under `delimcc_oneshot` |

---

## 1. `delimcc_oneshot.c` (minimal thin hooks)

### Current findings
- Each `Coroutine` runs on a dedicated fixed stack mapping (`STACK_SIZE` = 1 MiB on 64-bit, 256 KiB on 32-bit); frames never move.
- Currently tracks Helix roots via `void *helixStackRoots` inside `StackSlot`, `SuspendedStack`, and `Coroutine` (lines 154–156, 182–184, 202–204) and swaps via `scalanative_helix_swap_stack_roots` in `switchTo` (lines 1214–1218).
- `switchStacks` saves `[fp, resume_pc, fpcr/mxcsr]` at `self->sp` (`FRAME_FP`, `FRAME_PC`, `SWITCH_FRAME`).
- `scanWaitingStacks` (line 323), `scanCapturedStacks` (line 340), and `scanAnchoredStacks` (line 358) are the three GC root-scanning entrypoints.

### Minimal diff in `delimcc_oneshot.c`
1. Add one opaque pointer field (guarded by `#if defined(SCALANATIVE_GC_HELIX) && (UINTPTR_MAX == UINT64_MAX)`): `struct StackFrameSlice *sfs;` on `Coroutine`, `StackSlot`, and `SuspendedStack`.
2. In `scalanative_continuation_oneshot_suspend` / `addRoots` (park): call `StackSliceDelimccOneshot_Park(coro->sfs, topSp, coro->bounds.bottom, returnIP, ...)`.
   - Inside `StackSliceDelimccOneshot.c`:
     - External dedicated stack (`flags = 0`, i.e., **not** `SFS_FLAG_INLINE_PAYLOAD`).
     - `StackFrameSlice_Init(slice, (uintptr_t)sp, (uint32_t)(bottom - sp), 0U, parentSliceObj)`.
     - Populate `slice->topCsrValidMask` and `slice->topRegSaveSlots[]` from the saved switch context.
     - `StackFrameSlice_Publish(slice, SFS_StripCodePtr(returnIP), /*markDirty=*/true, wbFn, wbCtx)`.
3. In `scalanative_continuation_oneshot_resume` / `removeRoots` (resume): call `StackSliceDelimccOneshot_Resume(coro->sfs, ...)`.
   - Inside `StackSliceDelimccOneshot.c`:
     - `StackFrameSlice_BeginModify(slice)`.
     - `StackFrameSlice_CommitModified(slice, /*ip=*/0, /*markDirty=*/false, NULL, NULL)` (transitions back to `SFS_STATE_UNPUBLISHED` with zero write-barrier traffic).
4. In `scanWaitingStacks`, `scanCapturedStacks`, `scanAnchoredStacks`: call `StackSliceDelimccOneshot_ScanSTW` / `StackSliceDelimccOneshot_RelocateSTW`.
   - Inside `StackSliceDelimccOneshot.c`: dispatches to `StackFrameSlice_ScanChainSTW` (mark) or `StackFrameSlice_RelocateChainSTW` (evacuation/relocation) using `StackMap_Lookup` and `fallbackFn` for unknown C/FFI frames.

---

## 2. `delimcc_multishot.c` (minimal thin hooks)

### Current findings
- `Continuation` (lines 369–393) is allocated via `continuation_alloc_fn(sizeof(Continuation) + stack_size, alloc_arg)` with flexible `char stack[]`.
- `delimcc/setjmp.S` saves callee-saved GPRs, `fp`, `lr`/`rip`, `sp`, and FP control state into `lh_jmp_buf` (`ASM_JMPBUF_SIZE`: 72B x86_64 SysV, 192B AArch64, 256B Win64).
- Because Helix is a moving collector, storing an absolute payload pointer inside the `Continuation` header would dangle whenever Helix relocates the backing `BlobArray`.

### Minimal diff in `delimcc_multishot.c`
1. In `scalanative_continuation_multishot_suspend` (after `memcpy(continuation->stack, ...)` at line 570): call `StackSliceDelimccMultishot_CaptureAfterMemcpy(slice, (uintptr_t)continuation->stack, (uint32_t)continuation->size, resumePC, ...)`.
   - Inside `StackSliceDelimccMultishot.c`:
     - Allocates `StackFrameSlice` + copied stack bytes inside one `BlobArray` (or embeds `StackFrameSlice` immediately ahead of `stack[]`).
     - Calls `StackFrameSlice_Init(slice, (uintptr_t)payloadAddr, size, SFS_FLAG_INLINE_PAYLOAD, parentSliceObj)` so `payloadRef = (intptr_t)(payloadAddr - (uintptr_t)slice)` stays valid even after Helix moves the `BlobArray`!
     - Copies saved CSR slots from `lh_jmp_buf` into `topRegSaveSlots[]` and sets `topCsrValidMask`.
     - Calls `StackFrameSlice_Publish(slice, SFS_StripCodePtr(resumePC), true, wbFn, wbCtx)`.
2. In `__continuation_resume_impl` (around `memcpy(target, continuation->stack, ...)` at line 939): call `StackSliceDelimccMultishot_BeginResumeCopy` / `StackSliceDelimccMultishot_EndResumeCopy` (or `StackSliceDelimccMultishot_PrepareResume` inside a safepoint-excluded section) — since multi-shot continuations can be resumed multiple times, the GC scanner reads the immutable copied payload using `SFS_LOAD_ACQUIRE` via `StackFrameSlice_ScanChainSTW` / `StackFrameSlice_RelocateChainSTW` (or `StackFrameSlice_WalkChainConcurrent` if scanned concurrently) without disturbing subsequent resumes.

---

## 3. `Lower.scala` (minimal thin hook + `HelixLambdaEscape.scala`)

### Current findings
- Commit `5a90567ee` added a blanket fallback in `Lower.scala` (lines 2049–2056):
  - When `meta.usesOneShotContinuations && !meta.usesMultiShotContinuations`, `Op.Lambda` always calls `heapAlloc(n)` instead of `stackAlloc(slot, n)` and skips `HelixPushStackRoots` (at `1345` in `5a90567ee`).
- Note: `delimcc_oneshot` frames **never move**, so a stack-allocated lambda inside a suspended coroutine keeps a stable address across carrier migrations — **as long as** the lambda does not outlive the enclosing function frame that owns `slot` and is accurately visited/relocated (its captured heap refs!) by `StackFrameSlice v2`.

### Exact re-enable condition
In `HelixLambdaEscape.scala` (invoked by a single predicate line in `Lower.scala`):
```scala
def canStackAllocOneShotLambda(
    cls: Class,
    slot: Local,
    enclosingDefn: Defn.Define,
    meta: Metadata
): Boolean
```
Re-enable `stackAlloc(slot, n)` under `delimcc_oneshot` **only when all 3 hold**:
1. `meta.usesOneShotContinuations` is active **and** `StackFrameSlice v2` is enabled for the Helix runtime build.
2. **`forbidRefCaptures = true` (zero GC-ref / `Ptr` captures inside the stack-allocated lambda)**: LLVM statepoints and `HelixStatepointPlugin.cpp` treat `AllocaInst` as non-GC values, so captured heap references stored inside a stack `alloca` are NOT tracked or relocated by `ReferenceMap v2` unless captures are scalarized into SSA GC values or explicitly rooted outside the `alloca`.
3. Intra-procedural escape check proves the lambda reference does **not** escape the enclosing frame across a `suspend` / `continuation_oneshot_suspend` call (e.g., passed as argument to a suspend callback, stored into a heap field/array/global, or returned from the method).

Then `Lower.scala` stays a 1-line guard:
```scala
if (meta.usesOneShotContinuations && !meta.usesMultiShotContinuations &&
    !HelixLambdaEscape.canStackAllocOneShotLambda(cls, slot, currentDefn.get, meta)) {
  heapAlloc(n)
}
```

# Thin-Hook Diff Sites for `delimcc_oneshot.c` and `delimcc_multishot.c`

SPDX-License-Identifier: Apache-2.0

These are the minimal guarded hooks connecting upstream Scala Native continuation runtimes to the standalone shims in `nativelib/src/main/resources/scala-native/gc/shared/stackslice/`. No repository files have been edited yet.

> **32-bit builds:** The `#if defined(SCALANATIVE_GC_HELIX) && (UINTPTR_MAX == UINT64_MAX)` guard compiles out all `StackFrameSlice` fields and hooks cleanly on 32-bit targets, preserving existing fallback behavior with zero ABI change.

## 1. `delimcc_oneshot.c`

1. **Header & field guard** on `StackSlot`, `SuspendedStack`, and `Coroutine`:
   ```c
   #if defined(SCALANATIVE_GC_HELIX) && (UINTPTR_MAX == UINT64_MAX)
   #include "StackSliceDelimccOneshot.h"
   /* on StackSlot / SuspendedStack / Coroutine: */
   StackFrameSlice *sfs;
   #endif
   ```
2. **Lifecycle create/destroy** alongside coroutine/slot allocation and teardown (only destroy when `UNPUBLISHED`):
   ```c
   #if defined(SCALANATIVE_GC_HELIX) && (UINTPTR_MAX == UINT64_MAX)
   coro->sfs = StackSliceDelimccOneshot_Create();
   /* on teardown: */
   StackSliceDelimccOneshot_Destroy(coro->sfs);
   coro->sfs = NULL;
   #endif
   ```
3. **Park / suspend hook** (`scalanative_continuation_oneshot_suspend` / `addRoots`):
   `topSp` MUST point to the managed frame's real stack pointer after popping `SWITCH_FRAME` (`coro->sp + sizeof(SWITCH_FRAME)`), NOT raw `coro->sp`. Pass optional `[guardPageAddr, guardPageSize)` (`0, 0` when none) if a `PROT_NONE` guard page resides inside the coroutine stack interval.
   ```c
   #if defined(SCALANATIVE_GC_HELIX) && (UINTPTR_MAX == UINT64_MAX)
   uintptr_t topSp = StackSliceDelimccOneshot_AdjustedTopSp(
       (uintptr_t)coro->sp, sizeof(SWITCH_FRAME), (uintptr_t)coro->bounds.bottom);
   assert(topSp != 0U);
   int sfsRc = StackSliceDelimccOneshot_Park(
       coro->sfs, topSp, (uintptr_t)coro->bounds.bottom,
       returnIP, csrMask, csrSlots,
       guardPageAddr, guardPageSize,
       parentSliceObj, wbFn, wbCtx);
   assert(sfsRc == REFMAP_OK);
   #endif
   ```
4. **Resume hook** (`scalanative_continuation_oneshot_resume` / `removeRoots`):
   Export relocated `topRegSaveSlots[]` back into the coroutine's `SWITCH_FRAME` register save slots (or bind CSR save slots directly) before switching back to the coroutine stack.
   ```c
   #if defined(SCALANATIVE_GC_HELIX) && (UINTPTR_MAX == UINT64_MAX)
   uintptr_t relocatedCsr[REFMAP_MAX_CSR_REGS];
   uint16_t relocatedMask = 0U;
   int sfsRc = StackSliceDelimccOneshot_Resume(
       coro->sfs, relocatedCsr, REFMAP_MAX_CSR_REGS, &relocatedMask);
   assert(sfsRc == REFMAP_OK);
   /* Write each bit set in relocatedMask back into SWITCH_FRAME before switching
    * back to the coroutine stack:
    *   x86_64:  csr[0..5] -> rbx, rbp, r12, r13, r14, r15
    *   AArch64: csr[0..11] -> x19..x28, x29 (fp), x30 (lr)
    * for (uint32_t r = 0U; r < REFMAP_MAX_CSR_REGS; ++r) {
    *   if ((relocatedMask & (uint16_t)(1U << r)) != 0U) {
    *     switchFrame->csr[r] = relocatedCsr[r];
    *   }
    * } */
   #endif
   ```
   (Do not call re-entrantly while `GC_BUSY` is held on the same thread.)
5. **GC root-scan hooks** (`scanWaitingStacks`, `scanCapturedStacks`, `scanAnchoredStacks`):
   Wrap any conservative fallback callback with `StackSliceDelimccOneshot_GuardSkippingFallback` so a `PROT_NONE` guard page inside `[topSp, stackBottom)` is skipped instead of triggering `SIGSEGV`.
   ```c
   #if defined(SCALANATIVE_GC_HELIX) && (UINTPTR_MAX == UINT64_MAX)
   StackSliceDelimccOneshotGuardCtx guardCtx = {
       guardPageAddr, guardPageSize, fallbackFn, fallbackCtx};
   int sfsRc = StackSliceDelimccOneshot_ScanSTW(
       sfs, table, tableSize, lookupFn, lookupCtx,
       StackSliceDelimccOneshot_GuardSkippingFallback, &guardCtx,
       slotVisitor, derivedObserver, visitorCtx, &walked);
   assert(sfsRc == REFMAP_OK);
   #endif
   ```
   (Use `StackSliceDelimccOneshot_RelocateSTW` in moving/evacuation phases and `StackSliceDelimccOneshot_VisitHeaderRefs` when scanning slice headers.)

## 2. `delimcc_multishot.c`

1. **Header & sizing** when allocating the `BlobArray` backing buffer for `Continuation`:
   ```c
   #if defined(SCALANATIVE_GC_HELIX) && (UINTPTR_MAX == UINT64_MAX)
   #include "StackSliceDelimccMultishot.h"
   /* Reserve header + aligned payload inside the zeroed BlobArray: */
   size_t payloadOff = StackSliceDelimccMultishot_PayloadOffset(0U); /* 176B */
   size_t totalBytes = StackSliceDelimccMultishot_CalcBufferSize(
       (uint32_t)stack_size, 0U);
   assert(payloadOff != 0U && totalBytes != 0U);
   #endif
   ```
2. **Capture hook** (`scalanative_continuation_multishot_suspend`, immediately after `memcpy(continuation->stack, ...)`):
   ```c
   #if defined(SCALANATIVE_GC_HELIX) && (UINTPTR_MAX == UINT64_MAX)
   int sfsRc = StackSliceDelimccMultishot_CaptureAfterMemcpy(
       slice, (uintptr_t)payloadAddr, (uint32_t)continuation->size,
       resumePC, csrMask, csrSlots, parentSliceObj, wbFn, wbCtx);
   assert(sfsRc == REFMAP_OK);
   #endif
   ```
3. **Resume hook** (`__continuation_resume_impl`, immediately before `memcpy(target, ...)`):
   Use `BeginResumeCopy` / `EndResumeCopy` whenever a concurrent GC thread may enter `WalkConcurrent(..., REFMAP_WALK_RELOCATE)`. Copy relocated CSR roots back into `return_buf` before `_lh_longjmp`.
   ```c
   #if defined(SCALANATIVE_GC_HELIX) && (UINTPTR_MAX == UINT64_MAX)
   uintptr_t livePayload = 0U;
   uintptr_t relocatedCsr[REFMAP_MAX_CSR_REGS];
   uint16_t relocatedMask = 0U;
   int sfsRc = StackSliceDelimccMultishot_BeginResumeCopy(
       slice, &livePayload, relocatedCsr, REFMAP_MAX_CSR_REGS, &relocatedMask);
   if (sfsRc != REFMAP_OK) { return sfsRc; }
   /* memcpy(target, (const void *)livePayload, continuation->size); */
   sfsRc = StackSliceDelimccMultishot_EndResumeCopy(slice);
   assert(sfsRc == REFMAP_OK);
   /* Write each bit set in relocatedMask back into return_buf before _lh_longjmp:
    *   x86_64:  csr[0..5] -> rbx, rbp, r12, r13, r14, r15 in return_buf
    *   AArch64: csr[0..11] -> x19..x28, x29 (fp), x30 (lr) in return_buf */
   #endif
   ```
   (For STW-only or safepoint-excluded resume paths, `StackSliceDelimccMultishot_PrepareResume` performs the same validation and CSR export without incrementing the reader count. Multi-shot continuations remain `SFS_STATE_PUBLISHED` across repeated resumes; copy from `livePayload` so any prior `BlobArray` move by Helix is handled automatically.)
4. **GC root-scan / relocation hooks** inside the `BlobArray` scanner:
   ```c
   #if defined(SCALANATIVE_GC_HELIX) && (UINTPTR_MAX == UINT64_MAX)
   int sfsRc = StackSliceDelimccMultishot_RelocateSTW(
       slice, table, tableSize, lookupFn, lookupCtx, fallbackFn, fallbackCtx,
       slotVisitor, derivedObserver, visitorCtx, &walked);
   assert(sfsRc == REFMAP_OK);
   StackSliceDelimccMultishot_VisitHeaderRefs(slice, slotVisitor, visitorCtx);
   #endif
   ```
   (Both `StackSliceDelimccMultishot_WalkConcurrent(..., REFMAP_WALK_RELOCATE)` and `StackSliceDelimccMultishot_RelocateSTW` return `SFS_ERR_BUSY` while any resume-copy reader is active; the GC thread must wait/retry or fall back to STW once readers drain. A moving GC must also pin or defer evacuating any backing `BlobArray` while `(slice->flags & HELIX_MS_COPY_MASK) != 0U`.)

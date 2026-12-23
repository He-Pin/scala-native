# Thin-Hook Diff Sites for `delimcc_oneshot.c` and `delimcc_multishot.c`

License: Apache-2.0

These are the minimal 1–3 line guarded hooks connecting upstream Scala Native continuation runtimes to the standalone shims in `delimcc_shims/`. No repository files have been edited yet.

> **32-bit builds:** The `#if defined(SCALANATIVE_GC_HELIX) && (UINTPTR_MAX == UINT64_MAX)` guard compiles out all `StackFrameSlice` fields and hooks cleanly on 32-bit targets, preserving existing fallback behavior with zero ABI change.

## 1. `delimcc_oneshot.c`

1. **Header & field guard** on `StackSlot`, `SuspendedStack`, and `Coroutine`:
   ```c
   #if defined(SCALANATIVE_GC_HELIX) && (UINTPTR_MAX == UINT64_MAX)
   #include "HelixDelimccOneshot.h"
   /* on StackSlot / SuspendedStack / Coroutine: */
   StackFrameSlice *sfs;
   #endif
   ```
2. **Lifecycle create/destroy** alongside coroutine/slot allocation and teardown (only destroy when `UNPUBLISHED`):
   ```c
   #if defined(SCALANATIVE_GC_HELIX) && (UINTPTR_MAX == UINT64_MAX)
   coro->sfs = HelixDelimccOneshot_Create();
   /* on teardown: */
   HelixDelimccOneshot_Destroy(coro->sfs);
   coro->sfs = NULL;
   #endif
   ```
3. **Park / suspend hook** (`scalanative_continuation_oneshot_suspend` / `addRoots`):
   ```c
   #if defined(SCALANATIVE_GC_HELIX) && (UINTPTR_MAX == UINT64_MAX)
   int sfsRc = HelixDelimccOneshot_Park(
       coro->sfs, (uintptr_t)coro->sp, (uintptr_t)coro->bounds.bottom,
       returnIP, csrMask, csrSlots, parentSliceObj, wbFn, wbCtx);
   assert(sfsRc == REFMAP_OK);
   #endif
   ```
4. **Resume hook** (`scalanative_continuation_oneshot_resume` / `removeRoots`):
   ```c
   #if defined(SCALANATIVE_GC_HELIX) && (UINTPTR_MAX == UINT64_MAX)
   HelixDelimccOneshot_Resume(coro->sfs);
   #endif
   ```
   (Do not call re-entrantly while `GC_BUSY` is held on the same thread.)
5. **GC root-scan hooks** (`scanWaitingStacks`, `scanCapturedStacks`, `scanAnchoredStacks`):
   ```c
   #if defined(SCALANATIVE_GC_HELIX) && (UINTPTR_MAX == UINT64_MAX)
   int sfsRc = HelixDelimccOneshot_ScanSTW(
       sfs, table, tableSize, lookupFn, lookupCtx, fallbackFn, fallbackCtx,
       slotVisitor, derivedObserver, visitorCtx, &walked);
   assert(sfsRc == REFMAP_OK);
   #endif
   ```
   (Use `HelixDelimccOneshot_RelocateSTW` in moving/evacuation phases and `HelixDelimccOneshot_VisitHeaderRefs` when scanning slice headers.)

## 2. `delimcc_multishot.c`

1. **Header & sizing** when allocating the `BlobArray` backing buffer for `Continuation`:
   ```c
   #if defined(SCALANATIVE_GC_HELIX) && (UINTPTR_MAX == UINT64_MAX)
   #include "HelixDelimccMultishot.h"
   /* Reserve header + aligned payload inside the zeroed BlobArray: */
   size_t payloadOff = HelixDelimccMultishot_PayloadOffset(0U); /* 176B */
   size_t totalBytes = HelixDelimccMultishot_CalcBufferSize(
       (uint32_t)stack_size, 0U);
   assert(payloadOff != 0U && totalBytes != 0U);
   #endif
   ```
2. **Capture hook** (`scalanative_continuation_multishot_suspend`, immediately after `memcpy(continuation->stack, ...)`):
   ```c
   #if defined(SCALANATIVE_GC_HELIX) && (UINTPTR_MAX == UINT64_MAX)
   int sfsRc = HelixDelimccMultishot_CaptureAfterMemcpy(
       slice, (uintptr_t)payloadAddr, (uint32_t)continuation->size,
       resumePC, csrMask, csrSlots, parentSliceObj, wbFn, wbCtx);
   assert(sfsRc == REFMAP_OK);
   #endif
   ```
3. **Resume hook** (`__continuation_resume_impl`, immediately before `memcpy(target, ...)` inside a no-GC / safepoint-excluded window):
   ```c
   #if defined(SCALANATIVE_GC_HELIX) && (UINTPTR_MAX == UINT64_MAX)
   uintptr_t livePayload = 0U;
   int sfsRc = HelixDelimccMultishot_PrepareResume(slice, &livePayload);
   if (sfsRc != REFMAP_OK) { return sfsRc; }
   /* memcpy(target, (const void *)livePayload, continuation->size); */
   #endif
   ```
   (Multi-shot continuations remain `SFS_STATE_PUBLISHED` across repeated resumes; copy from `livePayload` so any prior `BlobArray` move by Helix is handled automatically.)
4. **GC root-scan / relocation hooks** inside the `BlobArray` scanner:
   ```c
   #if defined(SCALANATIVE_GC_HELIX) && (UINTPTR_MAX == UINT64_MAX)
   int sfsRc = HelixDelimccMultishot_RelocateSTW(
       slice, table, tableSize, lookupFn, lookupCtx, fallbackFn, fallbackCtx,
       slotVisitor, derivedObserver, visitorCtx, &walked);
   assert(sfsRc == REFMAP_OK);
   HelixDelimccMultishot_VisitHeaderRefs(slice, slotVisitor, visitorCtx);
   #endif
   ```

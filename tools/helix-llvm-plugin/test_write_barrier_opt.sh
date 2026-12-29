#!/bin/sh
# SPDX-License-Identifier: Apache-2.0
#
# Copyright 2026 Scala Native Contributors
#
# Regression tests for HelixOptimizer fresh-allocation write-barrier elision,
# direct SATB / card_fast elision, null-store card elision, indirect escape
# detection, and sound cold-path function attributes (without CC rewriting).
set -eu

SCRIPT_DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
TMP_DIR=$(mktemp -d)
trap 'rm -rf "$TMP_DIR"' EXIT

if [ -z "${LLVM_CONFIG:-}" ]; then
  for c in llvm-config-23 llvm-config-22 llvm-config-21 llvm-config-20 llvm-config-19 llvm-config-18 llvm-config-17 llvm-config-16 \
           /opt/homebrew/opt/llvm/bin/llvm-config \
           /usr/local/opt/llvm/bin/llvm-config \
           llvm-config; do
    if command -v "$c" >/dev/null 2>&1; then
      LLVM_CONFIG="$c"
      break
    fi
  done
fi
[ -n "${LLVM_CONFIG:-}" ] || { echo "FAIL: llvm-config not found" >&2; exit 1; }

LLVM_BIN=$("$LLVM_CONFIG" --bindir)
OPT="$LLVM_BIN/opt"
[ -x "$OPT" ] || { echo "FAIL: opt not found at $OPT" >&2; exit 1; }

PLUGIN=$(LLVM_CONFIG="$LLVM_CONFIG" sh "$SCRIPT_DIR/build.sh" --target optimizer)
[ -f "$PLUGIN" ] || { echo "FAIL: optimizer plugin not built" >&2; exit 1; }

cat > "$TMP_DIR/wb_cases.ll" << 'IR'
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

%HelixState = type { i8, i8, i8, i8, i64, i64, i64, i64, ptr, ptr, ptr }
@scalanative_GC_helix_state = external global %HelixState
@mutable_global = global ptr addrspace(1) null

declare ptr @scalanative_GC_alloc_small(ptr, i64)
declare ptr @scalanative_GC_helix_alloc_small_32(ptr)
declare ptr @scalanative_GC_alloc_large(ptr, i64)
declare void @scalanative_GC_helix_satb_fast(ptr)
declare void @scalanative_GC_helix_card_fast(ptr)
declare void @scalanative_GC_helix_pin(ptr)
declare ptr @scalanative_GC_helix_load_barrier(ptr, ptr)
declare void @scalanative_GC_helix_satb_keep_alive(ptr)
declare ptr @scalanative_GC_helix_weak_ref_get(ptr)
declare i1 @scalanative_GC_helix_weak_ref_refers_to(ptr, ptr)
declare void @scalanative_GC_helix_arraycopy_refs(ptr, ptr, i64)
declare void @scalanative_GC_helix_clone_barrier(ptr, ptr, i64)
declare void @llvm.memcpy.p0.p0.i64(ptr, ptr, i64, i1)
declare void @may_gc()
declare token @llvm.experimental.gc.statepoint.p0(i64 immarg, i32 immarg, ptr, i32 immarg, i32 immarg, ...)
declare ptr @llvm.experimental.gc.result.p0(token)

; 1. Positive: fresh small alloc + immediate store + direct satb_fast -> satb elided;
;    card_fast is conservatively preserved because opaque %rtti cannot be proven non-pinned.
define ptr @wb_fresh_direct_pos(ptr %rtti, ptr addrspace(1) %val) gc "statepoint-example" {
entry:
  %obj = call ptr @scalanative_GC_alloc_small(ptr %rtti, i64 32)
  %slot = getelementptr inbounds i8, ptr %obj, i64 8
  call void @scalanative_GC_helix_satb_fast(ptr %slot)
  store ptr addrspace(1) %val, ptr %slot, align 8
  call void @scalanative_GC_helix_card_fast(ptr %slot)
  ret ptr %obj
}

; 2. Positive: null store + card_fast -> card_fast elided, satb_fast preserved
define void @wb_null_store_pos(ptr %obj) gc "statepoint-example" {
entry:
  %slot = getelementptr inbounds i8, ptr %obj, i64 8
  call void @scalanative_GC_helix_satb_fast(ptr %slot)
  store ptr addrspace(1) null, ptr %slot, align 8
  call void @scalanative_GC_helix_card_fast(ptr %slot)
  ret void
}

; 3. Positive: null store + inline biased card mark -> card store elided
define void @wb_null_inline_card_pos(ptr %obj) gc "statepoint-example" {
entry:
  %slot = getelementptr inbounds i8, ptr %obj, i64 8
  store ptr addrspace(1) null, ptr %slot, align 8
  %si = ptrtoint ptr %slot to i64
  %ci = lshr i64 %si, 9
  %bias_ptr = getelementptr inbounds %HelixState, ptr @scalanative_GC_helix_state, i32 0, i32 10
  %bias = load ptr, ptr %bias_ptr, align 8
  %cptr = getelementptr inbounds i8, ptr %bias, i64 %ci
  store atomic i8 1, ptr %cptr monotonic, align 1
  ret void
}

; 4. Positive: null store + inline non-biased card mark (cardTable[(slot - heapBase) >> 9]) -> card store elided
define void @wb_null_unbiased_card_pos(ptr %obj) gc "statepoint-example" {
entry:
  %slot = getelementptr inbounds i8, ptr %obj, i64 8
  store ptr addrspace(1) null, ptr %slot, align 8
  %si = ptrtoint ptr %slot to i64
  %hb_ptr = getelementptr inbounds %HelixState, ptr @scalanative_GC_helix_state, i32 0, i32 4
  %hb = load i64, ptr %hb_ptr, align 8
  %off = sub i64 %si, %hb
  %ci = lshr i64 %off, 9
  %ct_ptr = getelementptr inbounds %HelixState, ptr @scalanative_GC_helix_state, i32 0, i32 9
  %ct = load ptr, ptr %ct_ptr, align 8
  %cptr = getelementptr inbounds i8, ptr %ct, i64 %ci
  store atomic i8 1, ptr %cptr monotonic, align 1
  ret void
}

; 5. Positive: non-heap alloca + satb_fast + card_fast -> both elided
define void @wb_nonheap_alloca_pos(ptr addrspace(1) %val) gc "statepoint-example" {
entry:
  %a = alloca ptr addrspace(1), align 8
  call void @scalanative_GC_helix_satb_fast(ptr %a)
  store ptr addrspace(1) %val, ptr %a, align 8
  call void @scalanative_GC_helix_card_fast(ptr %a)
  ret void
}

; 6. Negative safety: fresh small alloc + safepoint + store -> NEITHER elided
define ptr @wb_fresh_after_safepoint_neg(ptr %rtti, ptr addrspace(1) %val) gc "statepoint-example" {
entry:
  %obj = call ptr @scalanative_GC_alloc_small(ptr %rtti, i64 32)
  %slot = getelementptr inbounds i8, ptr %obj, i64 8
  call void @may_gc()
  call void @scalanative_GC_helix_satb_fast(ptr %slot)
  store ptr addrspace(1) %val, ptr %slot, align 8
  call void @scalanative_GC_helix_card_fast(ptr %slot)
  ret ptr %obj
}

; 7. Negative safety: fresh large alloc -> card_fast NOT elided
define ptr @wb_large_alloc_card_neg(ptr %rtti, ptr addrspace(1) %val) gc "statepoint-example" {
entry:
  %obj = call ptr @scalanative_GC_alloc_large(ptr %rtti, i64 131072)
  %slot = getelementptr inbounds i8, ptr %obj, i64 8
  store ptr addrspace(1) %val, ptr %slot, align 8
  call void @scalanative_GC_helix_card_fast(ptr %slot)
  ret ptr %obj
}

; 8. Negative safety: direct escape via store before barrier -> NOT elided
define ptr @wb_fresh_escape_neg(ptr %rtti, ptr %sink, ptr addrspace(1) %val) gc "statepoint-example" {
entry:
  %obj = call ptr @scalanative_GC_alloc_small(ptr %rtti, i64 32)
  %slot = getelementptr inbounds i8, ptr %obj, i64 8
  store ptr %obj, ptr %sink, align 8
  call void @scalanative_GC_helix_satb_fast(ptr %slot)
  store ptr addrspace(1) %val, ptr %slot, align 8
  ret ptr %obj
}

; 9. Negative safety: indirect escape via ptrtoint + store -> NOT elided
define ptr @wb_fresh_escape_ptrtoint_neg(ptr %rtti, ptr %sink, ptr addrspace(1) %val) gc "statepoint-example" {
entry:
  %obj = call ptr @scalanative_GC_alloc_small(ptr %rtti, i64 32)
  %slot = getelementptr inbounds i8, ptr %obj, i64 8
  %pi = ptrtoint ptr %obj to i64
  store i64 %pi, ptr %sink, align 8
  call void @scalanative_GC_helix_satb_fast(ptr %slot)
  store ptr addrspace(1) %val, ptr %slot, align 8
  ret ptr %obj
}

; 10. Negative safety: indirect escape via select + store -> NOT elided
define ptr @wb_fresh_escape_select_neg(ptr %rtti, ptr %other, i1 %cond, ptr %sink, ptr addrspace(1) %val) gc "statepoint-example" {
entry:
  %obj = call ptr @scalanative_GC_alloc_small(ptr %rtti, i64 32)
  %slot = getelementptr inbounds i8, ptr %obj, i64 8
  %sel = select i1 %cond, ptr %obj, ptr %other
  store ptr %sel, ptr %sink, align 8
  call void @scalanative_GC_helix_satb_fast(ptr %slot)
  store ptr addrspace(1) %val, ptr %slot, align 8
  ret ptr %obj
}

; 11. Negative safety: memcpy between alloc and SATB -> NOT elided
define ptr @wb_fresh_memcpy_neg(ptr %rtti, ptr %src, ptr addrspace(1) %val) gc "statepoint-example" {
entry:
  %obj = call ptr @scalanative_GC_alloc_small(ptr %rtti, i64 32)
  %slot = getelementptr inbounds i8, ptr %obj, i64 8
  call void @llvm.memcpy.p0.p0.i64(ptr %obj, ptr %src, i64 16, i1 false)
  call void @scalanative_GC_helix_satb_fast(ptr %slot)
  store ptr addrspace(1) %val, ptr %slot, align 8
  ret ptr %obj
}

; 12. Negative safety: fresh small alloc across loop backedge -> NOT elided
define ptr @wb_fresh_loop_neg(ptr %rtti, ptr addrspace(1) %val, i32 %n) gc "statepoint-example" {
entry:
  %obj = call ptr @scalanative_GC_alloc_small(ptr %rtti, i64 32)
  %slot = getelementptr inbounds i8, ptr %obj, i64 8
  br label %loop
loop:
  %i = phi i32 [ 0, %entry ], [ %next, %loop ]
  call void @scalanative_GC_helix_satb_fast(ptr %slot)
  store ptr addrspace(1) %val, ptr %slot, align 8
  call void @scalanative_GC_helix_card_fast(ptr %slot)
  %next = add i32 %i, 1
  %cond = icmp slt i32 %next, %n
  br i1 %cond, label %loop, label %exit
exit:
  ret ptr %obj
}

; 13. Negative safety: prior store to same slot -> satb_fast NOT elided
define ptr @wb_fresh_prior_store_neg(ptr %rtti, ptr addrspace(1) %val1, ptr addrspace(1) %val2) gc "statepoint-example" {
entry:
  %obj = call ptr @scalanative_GC_alloc_small(ptr %rtti, i64 32)
  %slot = getelementptr inbounds i8, ptr %obj, i64 8
  store ptr addrspace(1) %val1, ptr %slot, align 8
  call void @scalanative_GC_helix_satb_fast(ptr %slot)
  store ptr addrspace(1) %val2, ptr %slot, align 8
  ret ptr %obj
}

; 14. Negative safety: mutable non-constant GlobalVariable -> NOT elided
define void @wb_mutable_global_neg(ptr addrspace(1) %val) gc "statepoint-example" {
entry:
  call void @scalanative_GC_helix_satb_fast(ptr @mutable_global)
  store ptr addrspace(1) %val, ptr @mutable_global, align 8
  call void @scalanative_GC_helix_card_fast(ptr @mutable_global)
  ret void
}

; 15. Negative safety: volatile and atomic release card-mark stores -> NOT deleted
define void @wb_null_volatile_and_release_card_neg(ptr %obj) gc "statepoint-example" {
entry:
  %slot = getelementptr inbounds i8, ptr %obj, i64 8
  store ptr addrspace(1) null, ptr %slot, align 8
  %si = ptrtoint ptr %slot to i64
  %ci = lshr i64 %si, 9
  %bias_ptr = getelementptr inbounds %HelixState, ptr @scalanative_GC_helix_state, i32 0, i32 10
  %bias = load ptr, ptr %bias_ptr, align 8
  %cptr = getelementptr inbounds i8, ptr %bias, i64 %ci
  store volatile i8 1, ptr %cptr, align 1
  store atomic i8 1, ptr %cptr release, align 1
  ret void
}

; 16. Negative safety: direct SATB call followed by atomicrmw on same slot -> NOT elided
define ptr @wb_fresh_direct_atomic_after_neg(ptr %rtti, i64 %delta) gc "statepoint-example" {
entry:
  %obj = call ptr @scalanative_GC_alloc_small(ptr %rtti, i64 32)
  %slot = getelementptr inbounds i8, ptr %obj, i64 8
  call void @scalanative_GC_helix_satb_fast(ptr %slot)
  %old = atomicrmw add ptr %slot, i64 %delta monotonic, align 8
  ret ptr %obj
}

; 17. Negative safety: unrelated store i8 1 with lshr 9 NOT rooted at @scalanative_GC_helix_state -> NOT deleted
define void @wb_unrelated_lshr9_store_neg(ptr %obj, ptr %buf) gc "statepoint-example" {
entry:
  %slot = getelementptr inbounds i8, ptr %obj, i64 8
  store ptr addrspace(1) null, ptr %slot, align 8
  %si = ptrtoint ptr %slot to i64
  %ci = lshr i64 %si, 9
  %bptr = getelementptr inbounds i8, ptr %buf, i64 %ci
  store atomic i8 1, ptr %bptr monotonic, align 1
  ret void
}

; 17. Positive: small alloc WITH !helix.non_pinned_alloc -> satb + card_fast elided
define ptr @wb_fresh_md_card_fast_pos(ptr %rtti, ptr addrspace(1) %val) gc "statepoint-example" {
entry:
  %obj = call ptr @scalanative_GC_alloc_small(ptr %rtti, i64 32), !helix.non_pinned_alloc !0
  %slot = getelementptr inbounds i8, ptr %obj, i64 8
  call void @scalanative_GC_helix_satb_fast(ptr %slot)
  store ptr addrspace(1) %val, ptr %slot, align 8
  call void @scalanative_GC_helix_card_fast(ptr %slot)
  ret ptr %obj
}

; 17b. Positive: the same with the allocator for objects of 32 bytes
define ptr @wb_fresh_sized_pos(ptr %rtti, ptr addrspace(1) %val) gc "statepoint-example" {
entry:
  %obj = call ptr @scalanative_GC_helix_alloc_small_32(ptr %rtti), !helix.non_pinned_alloc !0
  %slot = getelementptr inbounds i8, ptr %obj, i64 8
  call void @scalanative_GC_helix_satb_fast(ptr %slot)
  store ptr addrspace(1) %val, ptr %slot, align 8
  call void @scalanative_GC_helix_card_fast(ptr %slot)
  ret ptr %obj
}

; 17c. Negative: without the metadata only satb is elided
define ptr @wb_fresh_sized_neg(ptr %rtti, ptr addrspace(1) %val) gc "statepoint-example" {
entry:
  %obj = call ptr @scalanative_GC_helix_alloc_small_32(ptr %rtti)
  %slot = getelementptr inbounds i8, ptr %obj, i64 8
  call void @scalanative_GC_helix_satb_fast(ptr %slot)
  store ptr addrspace(1) %val, ptr %slot, align 8
  call void @scalanative_GC_helix_card_fast(ptr %slot)
  ret ptr %obj
}

; 18. Positive: small alloc (exact 8KiB micro-region floor) WITH !helix.non_pinned_alloc -> inline biased card elided
define ptr @wb_fresh_md_inline_card_pos(ptr %rtti, ptr addrspace(1) %val) gc "statepoint-example" {
entry:
  %obj = call ptr @scalanative_GC_alloc_small(ptr %rtti, i64 8192), !helix.non_pinned_alloc !0
  %slot = getelementptr inbounds i8, ptr %obj, i64 8
  store ptr addrspace(1) %val, ptr %slot, align 8
  %si = ptrtoint ptr %slot to i64
  %ci = lshr i64 %si, 9
  %bias_ptr = getelementptr inbounds %HelixState, ptr @scalanative_GC_helix_state, i32 0, i32 10
  %bias = load ptr, ptr %bias_ptr, align 8
  %cptr = getelementptr inbounds i8, ptr %bias, i64 %ci
  store atomic i8 1, ptr %cptr monotonic, align 1
  ret ptr %obj
}

; 19. Negative: !helix.non_pinned_alloc present but size > 8KiB micro-region floor -> card_fast NOT elided
define ptr @wb_fresh_md_oversize_neg(ptr %rtti, ptr addrspace(1) %val) gc "statepoint-example" {
entry:
  %obj = call ptr @scalanative_GC_alloc_small(ptr %rtti, i64 8193), !helix.non_pinned_alloc !0
  %slot = getelementptr inbounds i8, ptr %obj, i64 8
  store ptr addrspace(1) %val, ptr %slot, align 8
  call void @scalanative_GC_helix_card_fast(ptr %slot)
  ret ptr %obj
}

; 20. Negative: !helix.non_pinned_alloc present but dynamic size -> card_fast NOT elided
define ptr @wb_fresh_md_dynsize_neg(ptr %rtti, i64 %sz, ptr addrspace(1) %val) gc "statepoint-example" {
entry:
  %obj = call ptr @scalanative_GC_alloc_small(ptr %rtti, i64 %sz), !helix.non_pinned_alloc !0
  %slot = getelementptr inbounds i8, ptr %obj, i64 8
  store ptr addrspace(1) %val, ptr %slot, align 8
  call void @scalanative_GC_helix_card_fast(ptr %slot)
  ret ptr %obj
}

; 21. Negative: !helix.non_pinned_alloc present + intervening safepoint -> card_fast NOT elided
define ptr @wb_fresh_md_safepoint_neg(ptr %rtti, ptr addrspace(1) %val) gc "statepoint-example" {
entry:
  %obj = call ptr @scalanative_GC_alloc_small(ptr %rtti, i64 32), !helix.non_pinned_alloc !0
  %slot = getelementptr inbounds i8, ptr %obj, i64 8
  call void @may_gc()
  store ptr addrspace(1) %val, ptr %slot, align 8
  call void @scalanative_GC_helix_card_fast(ptr %slot)
  ret ptr %obj
}

; 22. Negative: !helix.non_pinned_alloc present + indirect escape -> card_fast NOT elided
define ptr @wb_fresh_md_escape_neg(ptr %rtti, ptr %sink, ptr addrspace(1) %val) gc "statepoint-example" {
entry:
  %obj = call ptr @scalanative_GC_alloc_small(ptr %rtti, i64 32), !helix.non_pinned_alloc !0
  %slot = getelementptr inbounds i8, ptr %obj, i64 8
  %pi = ptrtoint ptr %obj to i64
  store i64 %pi, ptr %sink, align 8
  store ptr addrspace(1) %val, ptr %slot, align 8
  call void @scalanative_GC_helix_card_fast(ptr %slot)
  ret ptr %obj
}

; 23. Negative: 16KiB (in (8KiB, 64KiB]) MUST NOT be elided under conservative 8KiB floor
define ptr @wb_fresh_md_16kb_neg(ptr %rtti, ptr addrspace(1) %val) gc "statepoint-example" {
entry:
  %obj = call ptr @scalanative_GC_alloc_small(ptr %rtti, i64 16384), !helix.non_pinned_alloc !0
  %slot = getelementptr inbounds i8, ptr %obj, i64 8
  store ptr addrspace(1) %val, ptr %slot, align 8
  call void @scalanative_GC_helix_card_fast(ptr %slot)
  ret ptr %obj
}

; 24. Positive: GCStatepointInst wrapping alloc_small (size=32) WITH !helix.non_pinned_alloc -> card_fast elided
define ptr @wb_fresh_md_statepoint_pos(ptr %rtti, ptr addrspace(1) %val) gc "statepoint-example" {
entry:
  %tok = call token (i64, i32, ptr, i32, i32, ...) @llvm.experimental.gc.statepoint.p0(i64 1397638979, i32 0, ptr elementtype(ptr (ptr, i64)) @scalanative_GC_alloc_small, i32 2, i32 0, ptr %rtti, i64 32, i32 0, i32 0), !helix.non_pinned_alloc !0
  %obj = call ptr @llvm.experimental.gc.result.p0(token %tok)
  %slot = getelementptr inbounds i8, ptr %obj, i64 8
  store ptr addrspace(1) %val, ptr %slot, align 8
  call void @scalanative_GC_helix_card_fast(ptr %slot)
  ret ptr %obj
}

; 25. Negative: GCStatepointInst wrapping alloc_small (size=8193) WITH !helix.non_pinned_alloc -> card_fast NOT elided
; Proves actual_arg_begin() inspects the real SizeArg (8193), not numPatchBytes (0).
define ptr @wb_fresh_md_statepoint_oversize_neg(ptr %rtti, ptr addrspace(1) %val) gc "statepoint-example" {
entry:
  %tok = call token (i64, i32, ptr, i32, i32, ...) @llvm.experimental.gc.statepoint.p0(i64 1397638979, i32 0, ptr elementtype(ptr (ptr, i64)) @scalanative_GC_alloc_small, i32 2, i32 0, ptr %rtti, i64 8193, i32 0, i32 0), !helix.non_pinned_alloc !0
  %obj = call ptr @llvm.experimental.gc.result.p0(token %tok)
  %slot = getelementptr inbounds i8, ptr %obj, i64 8
  store ptr addrspace(1) %val, ptr %slot, align 8
  call void @scalanative_GC_helix_card_fast(ptr %slot)
  ret ptr %obj
}

!0 = !{}

; Reference all declared barrier helpers so optimizer inspects their declarations.
define void @touch_helpers(ptr %a, ptr %b, i64 %n) {
  call void @scalanative_GC_helix_pin(ptr %a)
  call void @scalanative_GC_helix_satb_keep_alive(ptr %a)
  %w1 = call ptr @scalanative_GC_helix_weak_ref_get(ptr %a)
  %w2 = call i1 @scalanative_GC_helix_weak_ref_refers_to(ptr %a, ptr %b)
  call void @scalanative_GC_helix_arraycopy_refs(ptr %a, ptr %b, i64 %n)
  call void @scalanative_GC_helix_clone_barrier(ptr %a, ptr %b, i64 %n)
  %lb = call ptr @scalanative_GC_helix_load_barrier(ptr %a, ptr %b)
  ret void
}
IR

HELIX_OPTIMIZER_STATS=1 HELIX_OPTIMIZER_VERIFY=1 "$OPT" \
  -load-pass-plugin="$PLUGIN" \
  -passes='default<O2>' \
  -S "$TMP_DIR/wb_cases.ll" -o "$TMP_DIR/out_x86.ll" 2> "$TMP_DIR/stats_x86.txt"

cat "$TMP_DIR/stats_x86.txt"

count_fn() {
  fn="$1"
  sym="$2"
  awk "/^define .*@${fn}\(/,/^}/" "$TMP_DIR/out_x86.ll" | grep -cE "$sym" || true
}

check_eq() {
  name="$1"
  got="$2"
  want="$3"
  if [ "$got" -ne "$want" ]; then
    echo "FAIL: $name (got $got, want $want)" >&2
    exit 1
  fi
  echo "PASS: $name ($got)"
}

check_eq wb_fresh_direct_pos_satb               "$(count_fn wb_fresh_direct_pos               'call .*@scalanative_GC_helix_satb_fast')" 0
check_eq wb_fresh_direct_pos_card               "$(count_fn wb_fresh_direct_pos               'call .*@scalanative_GC_helix_card_fast')" 1
check_eq wb_null_store_pos_satb                 "$(count_fn wb_null_store_pos                 'call .*@scalanative_GC_helix_satb_fast')" 1
check_eq wb_null_store_pos_card                 "$(count_fn wb_null_store_pos                 'call .*@scalanative_GC_helix_card_fast')" 0
check_eq wb_null_inline_card_pos                "$(count_fn wb_null_inline_card_pos           'store atomic i8 1')" 0
check_eq wb_null_unbiased_card_pos              "$(count_fn wb_null_unbiased_card_pos         'store atomic i8 1')" 0
check_eq wb_nonheap_alloca_pos_satb             "$(count_fn wb_nonheap_alloca_pos             'call .*@scalanative_GC_helix_satb_fast')" 0
check_eq wb_nonheap_alloca_pos_card             "$(count_fn wb_nonheap_alloca_pos             'call .*@scalanative_GC_helix_card_fast')" 0
check_eq wb_fresh_after_safepoint_neg_satb      "$(count_fn wb_fresh_after_safepoint_neg      'call .*@scalanative_GC_helix_satb_fast')" 1
check_eq wb_fresh_after_safepoint_neg_card      "$(count_fn wb_fresh_after_safepoint_neg      'call .*@scalanative_GC_helix_card_fast')" 1
check_eq wb_large_alloc_card_neg                "$(count_fn wb_large_alloc_card_neg           'call .*@scalanative_GC_helix_card_fast')" 1
check_eq wb_fresh_escape_neg_satb               "$(count_fn wb_fresh_escape_neg               'call .*@scalanative_GC_helix_satb_fast')" 1
check_eq wb_fresh_escape_ptrtoint_neg_satb      "$(count_fn wb_fresh_escape_ptrtoint_neg      'call .*@scalanative_GC_helix_satb_fast')" 1
check_eq wb_fresh_escape_select_neg_satb        "$(count_fn wb_fresh_escape_select_neg        'call .*@scalanative_GC_helix_satb_fast')" 1
check_eq wb_fresh_memcpy_neg_satb               "$(count_fn wb_fresh_memcpy_neg               'call .*@scalanative_GC_helix_satb_fast')" 1
check_eq wb_fresh_loop_neg_satb                 "$(count_fn wb_fresh_loop_neg                 'call .*@scalanative_GC_helix_satb_fast')" 1
check_eq wb_fresh_loop_neg_card                 "$(count_fn wb_fresh_loop_neg                 'call .*@scalanative_GC_helix_card_fast')" 1
check_eq wb_fresh_prior_store_neg_satb          "$(count_fn wb_fresh_prior_store_neg          'call .*@scalanative_GC_helix_satb_fast')" 1
check_eq wb_mutable_global_neg_satb             "$(count_fn wb_mutable_global_neg             'call .*@scalanative_GC_helix_satb_fast')" 1
check_eq wb_mutable_global_neg_card             "$(count_fn wb_mutable_global_neg             'call .*@scalanative_GC_helix_card_fast')" 1
check_eq wb_null_volatile_and_release_card_neg  "$(count_fn wb_null_volatile_and_release_card_neg 'store (volatile|atomic) i8 1')" 2
check_eq wb_fresh_direct_atomic_after_neg_satb  "$(count_fn wb_fresh_direct_atomic_after_neg  'call .*@scalanative_GC_helix_satb_fast')" 1
check_eq wb_unrelated_lshr9_store_neg           "$(count_fn wb_unrelated_lshr9_store_neg      'store atomic i8 1')" 1

check_eq wb_fresh_md_card_fast_pos_satb        "$(count_fn wb_fresh_md_card_fast_pos        'call .*@scalanative_GC_helix_satb_fast')" 0
check_eq wb_fresh_md_card_fast_pos_card        "$(count_fn wb_fresh_md_card_fast_pos        'call .*@scalanative_GC_helix_card_fast')" 0
check_eq wb_fresh_sized_pos_satb               "$(count_fn wb_fresh_sized_pos               'call .*@scalanative_GC_helix_satb_fast')" 0
check_eq wb_fresh_sized_pos_card               "$(count_fn wb_fresh_sized_pos               'call .*@scalanative_GC_helix_card_fast')" 0
check_eq wb_fresh_sized_neg_satb               "$(count_fn wb_fresh_sized_neg               'call .*@scalanative_GC_helix_satb_fast')" 0
check_eq wb_fresh_sized_neg_card               "$(count_fn wb_fresh_sized_neg               'call .*@scalanative_GC_helix_card_fast')" 1
check_eq wb_fresh_md_inline_card_pos           "$(count_fn wb_fresh_md_inline_card_pos       'store atomic i8 1')" 0
check_eq wb_fresh_md_oversize_neg_card         "$(count_fn wb_fresh_md_oversize_neg          'call .*@scalanative_GC_helix_card_fast')" 1
check_eq wb_fresh_md_dynsize_neg_card          "$(count_fn wb_fresh_md_dynsize_neg           'call .*@scalanative_GC_helix_card_fast')" 1
check_eq wb_fresh_md_safepoint_neg_card        "$(count_fn wb_fresh_md_safepoint_neg         'call .*@scalanative_GC_helix_card_fast')" 1
check_eq wb_fresh_md_escape_neg_card           "$(count_fn wb_fresh_md_escape_neg            'call .*@scalanative_GC_helix_card_fast')" 1
check_eq wb_fresh_md_16kb_neg_card             "$(count_fn wb_fresh_md_16kb_neg              'call .*@scalanative_GC_helix_card_fast')" 1
check_eq wb_fresh_md_statepoint_pos_card        "$(count_fn wb_fresh_md_statepoint_pos        'call .*@scalanative_GC_helix_card_fast')" 0
check_eq wb_fresh_md_statepoint_oversize_neg    "$(count_fn wb_fresh_md_statepoint_oversize_neg 'call .*@scalanative_GC_helix_card_fast')" 1
if ! grep -Eq 'card_elided_fresh=([3-9]|[1-9][0-9]+)\b' "$TMP_DIR/stats_x86.txt"; then
  echo "FAIL: expected card_elided_fresh >= 3" >&2
  exit 1
fi
echo "PASS: card_elided_fresh >= 3"

grep -q 'VERIFY FAIL' "$TMP_DIR/stats_x86.txt" && { echo "FAIL: verifier error" >&2; exit 1; }

get_fn_attrs() {
  fn="$1"
  DECL=$(grep -E "^declare .*@${fn}\(" "$TMP_DIR/out_x86.ll")
  ATTR_ID=$(echo "$DECL" | sed -n 's/.*#\([0-9]*\).*/\1/p')
  if [ -n "$ATTR_ID" ]; then
    grep -E "^attributes #${ATTR_ID} =" "$TMP_DIR/out_x86.ll"
  fi
}

# P0 #1: preserve_mostcc MUST NOT be forced on unflagged LLVM 16 IR
if grep -E '^declare .*@scalanative_GC_helix_' "$TMP_DIR/out_x86.ll" | grep -q 'preserve_mostcc'; then
  echo "FAIL: optimizer must NOT force preserve_mostcc" >&2
  exit 1
fi
echo "PASS: preserve_mostcc not forced"

# P0 #2: arraycopy_refs MUST NOT get gc-leaf-function
AC_ATTRS=$(get_fn_attrs scalanative_GC_helix_arraycopy_refs || true)
if echo "$AC_ATTRS" | grep -qE 'gc-leaf-function|nofree|nosync'; then
  echo "FAIL: arraycopy_refs received unsafe attrs: $AC_ATTRS" >&2
  exit 1
fi
echo "PASS: arraycopy_refs untouched"

# P0 #3: proven non-freeing helpers DO get nofree, nounwind, willreturn, gc-leaf-function
for f in scalanative_GC_helix_card_fast scalanative_GC_helix_pin scalanative_GC_helix_weak_ref_refers_to; do
  ATTRS=$(get_fn_attrs "$f")
  for a in nounwind nofree willreturn '"gc-leaf-function"'; do
    echo "$ATTRS" | grep -q "$a" || { echo "FAIL: $f missing $a: $ATTRS" >&2; exit 1; }
  done
  if echo "$ATTRS" | grep -q 'nosync'; then
    echo "FAIL: $f MUST NOT have nosync: $ATTRS" >&2
    exit 1
  fi
done
echo "PASS: card_fast/pin/weak_ref_refers_to have nofree+nounwind+willreturn+gc-leaf-function (no nosync)"

# P0 #3: workqueue-pushing helpers MUST NOT get nofree or nosync
for f in scalanative_GC_helix_satb_fast scalanative_GC_helix_load_barrier scalanative_GC_helix_satb_keep_alive scalanative_GC_helix_weak_ref_get scalanative_GC_helix_clone_barrier; do
  ATTRS=$(get_fn_attrs "$f")
  if echo "$ATTRS" | grep -qE 'nofree|nosync'; then
    echo "FAIL: $f MUST NOT have nofree/nosync: $ATTRS" >&2
    exit 1
  fi
  for a in nounwind willreturn '"gc-leaf-function"'; do
    echo "$ATTRS" | grep -q "$a" || { echo "FAIL: $f missing $a: $ATTRS" >&2; exit 1; }
  done
done
echo "PASS: satb/lvb/keep_alive/weak_ref_get/clone_barrier omit nofree/nosync"

# Verify allocating / safepoint functions untouched
for f in scalanative_GC_alloc_small scalanative_GC_alloc_large may_gc; do
  ATTRS=$(get_fn_attrs "$f" || true)
  if echo "$ATTRS" | grep -qE 'cold|nofree|nosync|willreturn|gc-leaf-function'; then
    echo "FAIL: $f received unsafe attrs: $ATTRS" >&2
    exit 1
  fi
done
echo "PASS: alloc/safepoint declarations untouched"

# Verify stats counters emitted (and cc_applied removed)
for k in satb_elided_direct= card_elided_fast_null= card_elided_fresh= card_elided_nonheap= attrs_applied=; do
  grep -q "$k" "$TMP_DIR/stats_x86.txt" || { echo "FAIL: missing stat $k" >&2; exit 1; }
done
if grep -q 'cc_applied=' "$TMP_DIR/stats_x86.txt"; then
  echo "FAIL: unexpected cc_applied stat still present" >&2
  exit 1
fi
echo "PASS: optimizer stats counters"

# Positive + negative tests for GCHelixPinRefReg inline asm in write barriers.
cat > "$TMP_DIR/wb_pin.ll" << 'IR'
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

declare ptr addrspace(1) @scalanative_GC_alloc_small(ptr, i64)
declare void @scalanative_GC_helix_satb_fast(ptr)
declare void @scalanative_GC_helix_card_fast(ptr)
@g_escape = external global ptr

define void @card_fast_null_through_pin_pos(ptr %slot) {
entry:
  %p = call ptr asm sideeffect "", "=r,0"(ptr %slot) #10
  store ptr addrspace(1) null, ptr %slot, align 8
  %p2 = call ptr asm sideeffect "", "=r,0"(ptr %p) #10
  call void @scalanative_GC_helix_card_fast(ptr %p2)
  ret void
}

define void @card_fast_null_real_asm_neg(ptr %slot) {
entry:
  store ptr addrspace(1) null, ptr %slot, align 8
  %p = call ptr asm sideeffect "nop", "=r,0"(ptr %slot) #10
  call void @scalanative_GC_helix_card_fast(ptr %p)
  ret void
}

define void @satb_fresh_escaped_via_pin_neg(ptr %rtti) {
entry:
  %obj = call ptr addrspace(1) @scalanative_GC_alloc_small(ptr %rtti, i64 32), !helix.non_pinned_alloc !0
  %obj0 = addrspacecast ptr addrspace(1) %obj to ptr
  %p = call ptr asm sideeffect "", "=r,0"(ptr %obj0) #10
  store ptr %p, ptr @g_escape, align 8
  %slot = getelementptr i8, ptr %obj0, i64 16
  call void @scalanative_GC_helix_satb_fast(ptr %slot)
  store ptr addrspace(1) null, ptr %slot, align 8
  ret void
}

define void @satb_fresh_cmpxchg_on_pin_neg(ptr %rtti) {
entry:
  %obj = call ptr addrspace(1) @scalanative_GC_alloc_small(ptr %rtti, i64 32), !helix.non_pinned_alloc !0
  %obj0 = addrspacecast ptr addrspace(1) %obj to ptr
  %slot = getelementptr i8, ptr %obj0, i64 16
  %pinned_slot = call ptr asm sideeffect "", "=r,0"(ptr %slot) #10
  call void @scalanative_GC_helix_satb_fast(ptr %slot)
  %cx = cmpxchg ptr %pinned_slot, i64 0, i64 1 seq_cst seq_cst
  ret void
}

define void @satb_fresh_rmw_on_pin_neg(ptr %rtti) {
entry:
  %obj = call ptr addrspace(1) @scalanative_GC_alloc_small(ptr %rtti, i64 32), !helix.non_pinned_alloc !0
  %obj0 = addrspacecast ptr addrspace(1) %obj to ptr
  %pinned_obj = call ptr asm sideeffect "", "=r,0"(ptr %obj0) #10
  %slot = getelementptr i8, ptr %obj0, i64 16
  call void @scalanative_GC_helix_satb_fast(ptr %slot)
  %pinned_slot = getelementptr i8, ptr %pinned_obj, i64 16
  %rmw = atomicrmw xchg ptr %pinned_slot, i64 1 seq_cst
  ret void
}

attributes #10 = { nounwind memory(inaccessiblemem: readwrite) "gc-leaf-function" }
!0 = !{}
IR

HELIX_OPTIMIZER_STATS=1 HELIX_OPTIMIZER_VERIFY=1 "$OPT"   -load-pass-plugin="$PLUGIN"   -passes='default<O0>'   -S "$TMP_DIR/wb_pin.ll" -o "$TMP_DIR/wb_pin_out.ll" 2> "$TMP_DIR/wb_pin_stats.txt"
cat "$TMP_DIR/wb_pin_stats.txt"
grep -q 'VERIFY FAIL' "$TMP_DIR/wb_pin_stats.txt" && { echo "FAIL: wb_pin verifier error" >&2; exit 1; }

CARD_POS=$(awk '/^define void @card_fast_null_through_pin_pos\(/,/^}/' "$TMP_DIR/wb_pin_out.ll" | grep -c 'call void @scalanative_GC_helix_card_fast' || true)
[ "$CARD_POS" -eq 0 ] || { echo "FAIL: expected card_fast_null_through_pin_pos to elide card_fast, got $CARD_POS" >&2; exit 1; }

CARD_NEG=$(awk '/^define void @card_fast_null_real_asm_neg\(/,/^}/' "$TMP_DIR/wb_pin_out.ll" | grep -c 'call void @scalanative_GC_helix_card_fast' || true)
[ "$CARD_NEG" -eq 1 ] || { echo "FAIL: expected card_fast_null_real_asm_neg to keep card_fast, got $CARD_NEG" >&2; exit 1; }

SATB_ESC=$(awk '/^define void @satb_fresh_escaped_via_pin_neg\(/,/^}/' "$TMP_DIR/wb_pin_out.ll" | grep -c 'call void @scalanative_GC_helix_satb_fast' || true)
[ "$SATB_ESC" -eq 1 ] || { echo "FAIL: expected satb_fresh_escaped_via_pin_neg to keep satb_fast, got $SATB_ESC" >&2; exit 1; }
echo "PASS: write-barrier noop pin asm positive/negative tests"

SATB_CX=$(awk '/^define void @satb_fresh_cmpxchg_on_pin_neg\(/,/^}/' "$TMP_DIR/wb_pin_out.ll" | grep -c 'call void @scalanative_GC_helix_satb_fast' || true)
[ "$SATB_CX" -eq 1 ] || { echo "FAIL: expected satb_fresh_cmpxchg_on_pin_neg to keep satb_fast, got $SATB_CX" >&2; exit 1; }

SATB_RMW=$(awk '/^define void @satb_fresh_rmw_on_pin_neg\(/,/^}/' "$TMP_DIR/wb_pin_out.ll" | grep -c 'call void @scalanative_GC_helix_satb_fast' || true)
[ "$SATB_RMW" -eq 1 ] || { echo "FAIL: expected satb_fresh_rmw_on_pin_neg to keep satb_fast, got $SATB_RMW" >&2; exit 1; }
echo "PASS: P1 atomic cmpxchg/rmw on pin-wrapped slot keeps satb_fast"

echo "ALL PASS"

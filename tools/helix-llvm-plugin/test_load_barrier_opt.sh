#!/bin/sh
# SPDX-License-Identifier: Apache-2.0
#
# Copyright 2026 Scala Native Contributors
#
# Regression tests for HelixOptimizer load-barrier null-check elision,
# post-O2 call-level duplicate/chained load-barrier elimination, and
# non-aliasing card-table / disjoint global store handling.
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

cat > "$TMP_DIR/cases.ll" << 'IR'
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

%HelixState = type { i8, i8, i8, i8, i64, i64, i64, i64, ptr, ptr, ptr }
@scalanative_GC_helix_state = external global %HelixState
@unrelated_global = global i64 0

declare ptr @scalanative_GC_helix_load_barrier(ptr, ptr)
declare void @may_gc()

; 1. Non-statepoint (addrspace 0) null-check-only load barrier
define i1 @lb_nullcheck_as0(ptr %slot) gc "statepoint-example" {
entry:
  %v = load ptr, ptr %slot, align 8
  %evac = load i8, ptr @scalanative_GC_helix_state, align 1
  %cond = icmp ne i8 %evac, 0
  br i1 %cond, label %cold, label %merge
cold:
  %fwd = call ptr @scalanative_GC_helix_load_barrier(ptr %v, ptr %slot)
  br label %merge
merge:
  %res = phi ptr [ %v, %entry ], [ %fwd, %cold ]
  %is_null = icmp eq ptr %res, null
  ret i1 %is_null
}

; 2. Statepoint (addrspace 1) nullGuardFirst (3-pred) null-check-only barrier
define i1 @lb_nullcheck_nullguard_first(ptr addrspace(1) %slot) gc "statepoint-example" {
entry:
  %v = load ptr addrspace(1), ptr addrspace(1) %slot, align 8
  %is_null0 = icmp eq ptr addrspace(1) %v, null
  br i1 %is_null0, label %merge, label %check_evac
check_evac:
  %evac = load i8, ptr @scalanative_GC_helix_state, align 1
  %cond = icmp ne i8 %evac, 0
  br i1 %cond, label %cold, label %merge
cold:
  %raw_v = addrspacecast ptr addrspace(1) %v to ptr
  %raw_s = addrspacecast ptr addrspace(1) %slot to ptr
  %fwd = call ptr @scalanative_GC_helix_load_barrier(ptr %raw_v, ptr %raw_s)
  %fwd1 = addrspacecast ptr %fwd to ptr addrspace(1)
  br label %merge
merge:
  %res = phi ptr addrspace(1) [ null, %entry ], [ %v, %check_evac ], [ %fwd1, %cold ]
  %is_null = icmp eq ptr addrspace(1) %res, null
  ret i1 %is_null
}

; 3. Duplicate load barrier separated by a non-aliasing card-table store
define i64 @lb_dup_across_card_store(ptr addrspace(1) %slot, i64 %card_idx) gc "statepoint-example" {
entry:
  %v = load ptr addrspace(1), ptr addrspace(1) %slot, align 8
  %evac = load i8, ptr @scalanative_GC_helix_state, align 1
  %cond = icmp ne i8 %evac, 0
  br i1 %cond, label %cold1, label %merge1
cold1:
  %raw_v1 = addrspacecast ptr addrspace(1) %v to ptr
  %raw_s1 = addrspacecast ptr addrspace(1) %slot to ptr
  %fwd1 = call ptr @scalanative_GC_helix_load_barrier(ptr %raw_v1, ptr %raw_s1)
  %fwd1_as1 = addrspacecast ptr %fwd1 to ptr addrspace(1)
  br label %merge1
merge1:
  %p1 = phi ptr addrspace(1) [ %v, %entry ], [ %fwd1_as1, %cold1 ]
  %bias_ptr = getelementptr inbounds %HelixState, ptr @scalanative_GC_helix_state, i32 0, i32 10
  %bias = load ptr, ptr %bias_ptr, align 8
  %cptr = getelementptr inbounds i8, ptr %bias, i64 %card_idx
  store atomic i8 1, ptr %cptr monotonic, align 1
  br i1 %cond, label %cold2, label %merge2
cold2:
  %raw_v2 = addrspacecast ptr addrspace(1) %v to ptr
  %raw_s2 = addrspacecast ptr addrspace(1) %slot to ptr
  %fwd2 = call ptr @scalanative_GC_helix_load_barrier(ptr %raw_v2, ptr %raw_s2)
  %fwd2_as1 = addrspacecast ptr %fwd2 to ptr addrspace(1)
  br label %merge2
merge2:
  %p2 = phi ptr addrspace(1) [ %v, %merge1 ], [ %fwd2_as1, %cold2 ]
  %a = load i64, ptr addrspace(1) %p1, align 8
  %b = load i64, ptr addrspace(1) %p2, align 8
  %sum = add i64 %a, %b
  ret i64 %sum
}

; 4. Duplicate load barrier in non-statepoint (addrspace 0) mode
define i64 @lb_dup_as0(ptr %slot) gc "statepoint-example" {
entry:
  %v = load ptr, ptr %slot, align 8
  %evac = load i8, ptr @scalanative_GC_helix_state, align 1
  %cond = icmp ne i8 %evac, 0
  br i1 %cond, label %cold1, label %merge1
cold1:
  %fwd1 = call ptr @scalanative_GC_helix_load_barrier(ptr %v, ptr %slot)
  br label %merge1
merge1:
  %p1 = phi ptr [ %v, %entry ], [ %fwd1, %cold1 ]
  br i1 %cond, label %cold2, label %merge2
cold2:
  %fwd2 = call ptr @scalanative_GC_helix_load_barrier(ptr %v, ptr %slot)
  br label %merge2
merge2:
  %p2 = phi ptr [ %v, %merge1 ], [ %fwd2, %cold2 ]
  %a = load i64, ptr %p1, align 8
  %b = load i64, ptr %p2, align 8
  %sum = add i64 %a, %b
  ret i64 %sum
}

; 5. Chained load barrier on already-barriered value
define i64 @lb_chained_same_val(ptr addrspace(1) %slot) gc "statepoint-example" {
entry:
  %v = load ptr addrspace(1), ptr addrspace(1) %slot, align 8
  %evac = load i8, ptr @scalanative_GC_helix_state, align 1
  %cond = icmp ne i8 %evac, 0
  br i1 %cond, label %cold1, label %merge1
cold1:
  %raw_v1 = addrspacecast ptr addrspace(1) %v to ptr
  %raw_s1 = addrspacecast ptr addrspace(1) %slot to ptr
  %fwd1 = call ptr @scalanative_GC_helix_load_barrier(ptr %raw_v1, ptr %raw_s1)
  %fwd1_as1 = addrspacecast ptr %fwd1 to ptr addrspace(1)
  br label %merge1
merge1:
  %p1 = phi ptr addrspace(1) [ %v, %entry ], [ %fwd1_as1, %cold1 ]
  br i1 %cond, label %cold2, label %merge2
cold2:
  %raw_p1 = addrspacecast ptr addrspace(1) %p1 to ptr
  %raw_s2 = addrspacecast ptr addrspace(1) %slot to ptr
  %fwd2 = call ptr @scalanative_GC_helix_load_barrier(ptr %raw_p1, ptr %raw_s2)
  %fwd2_as1 = addrspacecast ptr %fwd2 to ptr addrspace(1)
  br label %merge2
merge2:
  %p2 = phi ptr addrspace(1) [ %p1, %merge1 ], [ %fwd2_as1, %cold2 ]
  %a = load i64, ptr addrspace(1) %p1, align 8
  %b = load i64, ptr addrspace(1) %p2, align 8
  %sum = add i64 %a, %b
  ret i64 %sum
}

; 6. Duplicate load barrier across disjoint GlobalVariable store
define i64 @lb_dup_across_global_store(ptr addrspace(1) %slot) gc "statepoint-example" {
entry:
  %v = load ptr addrspace(1), ptr addrspace(1) %slot, align 8
  %evac = load i8, ptr @scalanative_GC_helix_state, align 1
  %cond = icmp ne i8 %evac, 0
  br i1 %cond, label %cold1, label %merge1
cold1:
  %raw_v1 = addrspacecast ptr addrspace(1) %v to ptr
  %raw_s1 = addrspacecast ptr addrspace(1) %slot to ptr
  %fwd1 = call ptr @scalanative_GC_helix_load_barrier(ptr %raw_v1, ptr %raw_s1)
  %fwd1_as1 = addrspacecast ptr %fwd1 to ptr addrspace(1)
  br label %merge1
merge1:
  %p1 = phi ptr addrspace(1) [ %v, %entry ], [ %fwd1_as1, %cold1 ]
  store i64 42, ptr @unrelated_global, align 8
  br i1 %cond, label %cold2, label %merge2
cold2:
  %raw_v2 = addrspacecast ptr addrspace(1) %v to ptr
  %raw_s2 = addrspacecast ptr addrspace(1) %slot to ptr
  %fwd2 = call ptr @scalanative_GC_helix_load_barrier(ptr %raw_v2, ptr %raw_s2)
  %fwd2_as1 = addrspacecast ptr %fwd2 to ptr addrspace(1)
  br label %merge2
merge2:
  %p2 = phi ptr addrspace(1) [ %v, %merge1 ], [ %fwd2_as1, %cold2 ]
  %a = load i64, ptr addrspace(1) %p1, align 8
  %b = load i64, ptr addrspace(1) %p2, align 8
  %sum = add i64 %a, %b
  ret i64 %sum
}

; 7. Negative test: safepoint between two load barriers MUST preserve both
define i64 @lb_dup_across_safepoint_neg(ptr addrspace(1) %slot) gc "statepoint-example" {
entry:
  %v = load ptr addrspace(1), ptr addrspace(1) %slot, align 8
  %evac = load i8, ptr @scalanative_GC_helix_state, align 1
  %cond = icmp ne i8 %evac, 0
  br i1 %cond, label %cold1, label %merge1
cold1:
  %raw_v1 = addrspacecast ptr addrspace(1) %v to ptr
  %raw_s1 = addrspacecast ptr addrspace(1) %slot to ptr
  %fwd1 = call ptr @scalanative_GC_helix_load_barrier(ptr %raw_v1, ptr %raw_s1)
  %fwd1_as1 = addrspacecast ptr %fwd1 to ptr addrspace(1)
  br label %merge1
merge1:
  %p1 = phi ptr addrspace(1) [ %v, %entry ], [ %fwd1_as1, %cold1 ]
  call void @may_gc()
  br i1 %cond, label %cold2, label %merge2
cold2:
  %raw_v2 = addrspacecast ptr addrspace(1) %v to ptr
  %raw_s2 = addrspacecast ptr addrspace(1) %slot to ptr
  %fwd2 = call ptr @scalanative_GC_helix_load_barrier(ptr %raw_v2, ptr %raw_s2)
  %fwd2_as1 = addrspacecast ptr %fwd2 to ptr addrspace(1)
  br label %merge2
merge2:
  %p2 = phi ptr addrspace(1) [ %v, %merge1 ], [ %fwd2_as1, %cold2 ]
  %a = load i64, ptr addrspace(1) %p1, align 8
  %b = load i64, ptr addrspace(1) %p2, align 8
  %sum = add i64 %a, %b
  ret i64 %sum
}

; 8. Negative test: unknown heap store between two load barriers MUST preserve both
define i64 @lb_dup_across_heap_store_neg(ptr addrspace(1) %slot, ptr addrspace(1) %other) gc "statepoint-example" {
entry:
  %v = load ptr addrspace(1), ptr addrspace(1) %slot, align 8
  %evac = load i8, ptr @scalanative_GC_helix_state, align 1
  %cond = icmp ne i8 %evac, 0
  br i1 %cond, label %cold1, label %merge1
cold1:
  %raw_v1 = addrspacecast ptr addrspace(1) %v to ptr
  %raw_s1 = addrspacecast ptr addrspace(1) %slot to ptr
  %fwd1 = call ptr @scalanative_GC_helix_load_barrier(ptr %raw_v1, ptr %raw_s1)
  %fwd1_as1 = addrspacecast ptr %fwd1 to ptr addrspace(1)
  br label %merge1
merge1:
  %p1 = phi ptr addrspace(1) [ %v, %entry ], [ %fwd1_as1, %cold1 ]
  store ptr addrspace(1) null, ptr addrspace(1) %other, align 8
  br i1 %cond, label %cold2, label %merge2
cold2:
  %raw_v2 = addrspacecast ptr addrspace(1) %v to ptr
  %raw_s2 = addrspacecast ptr addrspace(1) %slot to ptr
  %fwd2 = call ptr @scalanative_GC_helix_load_barrier(ptr %raw_v2, ptr %raw_s2)
  %fwd2_as1 = addrspacecast ptr %fwd2 to ptr addrspace(1)
  br label %merge2
merge2:
  %p2 = phi ptr addrspace(1) [ %v, %merge1 ], [ %fwd2_as1, %cold2 ]
  %a = load i64, ptr addrspace(1) %p1, align 8
  %b = load i64, ptr addrspace(1) %p2, align 8
  %sum = add i64 %a, %b
  ret i64 %sum
}

; 9. Negative test: store to @scalanative_GC_helix_state invalidates LB cache
define i64 @lb_dup_across_state_store_neg(ptr addrspace(1) %slot, i8 %flag) gc "statepoint-example" {
entry:
  %v = load ptr addrspace(1), ptr addrspace(1) %slot, align 8
  %evac = load i8, ptr @scalanative_GC_helix_state, align 1
  %cond = icmp ne i8 %evac, 0
  br i1 %cond, label %cold1, label %merge1
cold1:
  %raw_v1 = addrspacecast ptr addrspace(1) %v to ptr
  %raw_s1 = addrspacecast ptr addrspace(1) %slot to ptr
  %fwd1 = call ptr @scalanative_GC_helix_load_barrier(ptr %raw_v1, ptr %raw_s1)
  %fwd1_as1 = addrspacecast ptr %fwd1 to ptr addrspace(1)
  br label %merge1
merge1:
  %p1 = phi ptr addrspace(1) [ %v, %entry ], [ %fwd1_as1, %cold1 ]
  store i8 %flag, ptr @scalanative_GC_helix_state, align 1
  %evac2 = load i8, ptr @scalanative_GC_helix_state, align 1
  %cond2 = icmp ne i8 %evac2, 0
  br i1 %cond2, label %cold2, label %merge2
cold2:
  %raw_v2 = addrspacecast ptr addrspace(1) %v to ptr
  %raw_s2 = addrspacecast ptr addrspace(1) %slot to ptr
  %fwd2 = call ptr @scalanative_GC_helix_load_barrier(ptr %raw_v2, ptr %raw_s2)
  %fwd2_as1 = addrspacecast ptr %fwd2 to ptr addrspace(1)
  br label %merge2
merge2:
  %p2 = phi ptr addrspace(1) [ %v, %merge1 ], [ %fwd2_as1, %cold2 ]
  %a = load i64, ptr addrspace(1) %p1, align 8
  %b = load i64, ptr addrspace(1) %p2, align 8
  %sum = add i64 %a, %b
  ret i64 %sum
}

; 10. Negative test: escaping pointer / non-null comparison MUST preserve barrier
define i1 @lb_escaping_cmp_neg(ptr %slot, ptr %other) gc "statepoint-example" {
entry:
  %v = load ptr, ptr %slot, align 8
  %evac = load i8, ptr @scalanative_GC_helix_state, align 1
  %cond = icmp ne i8 %evac, 0
  br i1 %cond, label %cold, label %merge
cold:
  %fwd = call ptr @scalanative_GC_helix_load_barrier(ptr %v, ptr %slot)
  br label %merge
merge:
  %res = phi ptr [ %v, %entry ], [ %fwd, %cold ]
  %eq = icmp eq ptr %res, %other
  ret i1 %eq
}

; 11. Negative test: 3-pred MergeBB with real use MUST NOT trigger diamond dup elision
define i64 @lb_3pred_real_use_neg(ptr addrspace(1) %slot, ptr addrspace(1) %alt_val, i1 %alt, i1 %cond2) gc "statepoint-example" {
entry:
  %v = load ptr addrspace(1), ptr addrspace(1) %slot, align 8
  %evac = load i8, ptr @scalanative_GC_helix_state, align 1
  %cond = icmp ne i8 %evac, 0
  br i1 %cond, label %cold1, label %merge1
cold1:
  %raw_v1 = addrspacecast ptr addrspace(1) %v to ptr
  %raw_s1 = addrspacecast ptr addrspace(1) %slot to ptr
  %fwd1 = call ptr @scalanative_GC_helix_load_barrier(ptr %raw_v1, ptr %raw_s1)
  %fwd1_as1 = addrspacecast ptr %fwd1 to ptr addrspace(1)
  br label %merge1
merge1:
  %p1 = phi ptr addrspace(1) [ %v, %entry ], [ %fwd1_as1, %cold1 ]
  br i1 %alt, label %alt_bb, label %check2
alt_bb:
  br label %merge2
check2:
  br i1 %cond2, label %cold2, label %merge2
cold2:
  %raw_v2 = addrspacecast ptr addrspace(1) %v to ptr
  %raw_s2 = addrspacecast ptr addrspace(1) %slot to ptr
  %fwd2 = call ptr @scalanative_GC_helix_load_barrier(ptr %raw_v2, ptr %raw_s2)
  %fwd2_as1 = addrspacecast ptr %fwd2 to ptr addrspace(1)
  br label %merge2
merge2:
  %p2 = phi ptr addrspace(1) [ %alt_val, %alt_bb ], [ %v, %check2 ], [ %fwd2_as1, %cold2 ]
  %a = load i64, ptr addrspace(1) %p1, align 8
  %b = load i64, ptr addrspace(1) %p2, align 8
  %sum = add i64 %a, %b
  ret i64 %sum
}
; 12. Positive: Compressed-ref select-form duplicate LB across GCHelixPinRefReg
define i64 @lb_cref_select_dup_pos(ptr %slot) gc "statepoint-example" {
entry:
  %r1 = load i32, ptr %slot, align 4
  %z1 = zext i32 %r1 to i64
  %s1 = shl nuw nsw i64 %z1, 3
  %base1 = load i64, ptr getelementptr inbounds (%HelixState, ptr @scalanative_GC_helix_state, i64 0, i32 6), align 8, !invariant.load !0
  %a1 = add i64 %s1, %base1
  %n1 = icmp eq i32 %r1, 0
  %p1_raw = inttoptr i64 %a1 to ptr
  %d1 = select i1 %n1, ptr null, ptr %p1_raw
  %evac = load i8, ptr @scalanative_GC_helix_state, align 1
  %cond = icmp ne i8 %evac, 0
  br i1 %cond, label %cold1, label %merge1
cold1:
  %fwd1 = call ptr @scalanative_GC_helix_load_barrier(ptr %d1, ptr nonnull %slot)
  br label %merge1
merge1:
  %m1 = phi ptr [ %d1, %entry ], [ %fwd1, %cold1 ]
  %pin = call ptr asm sideeffect "", "=r,0"(ptr %m1) nounwind memory(inaccessiblemem: readwrite) "gc-leaf-function"
  %r2 = load i32, ptr %slot, align 4
  %z2 = zext i32 %r2 to i64
  %s2 = shl nuw nsw i64 %z2, 3
  %a2 = add i64 %base1, %s2
  %n2 = icmp eq i32 0, %r2
  %p2_raw = inttoptr i64 %a2 to ptr
  %d2 = select i1 %n2, ptr null, ptr %p2_raw
  %pin2 = call ptr asm sideeffect "", "=r,0"(ptr %d2) nounwind memory(inaccessiblemem: readwrite) "gc-leaf-function"
  br i1 %cond, label %cold2, label %merge2
cold2:
  %fwd2 = call ptr @scalanative_GC_helix_load_barrier(ptr %pin2, ptr nonnull %slot)
  br label %merge2
merge2:
  %m2 = phi ptr [ %pin2, %merge1 ], [ %fwd2, %cold2 ]
  %val1 = load i64, ptr %pin, align 8
  %val2 = load i64, ptr %m2, align 8
  %sum = add i64 %val1, %val2
  ret i64 %sum
}

; 13. Positive: Compressed-ref and+sext form duplicate LB (reversed operand orders)
define i64 @lb_cref_and_sext_dup_pos(ptr %slot) gc "statepoint-example" {
entry:
  %r1 = load i32, ptr %slot, align 4
  %z1 = zext i32 %r1 to i64
  %s1 = shl nuw nsw i64 %z1, 3
  %base1 = load i64, ptr getelementptr inbounds (%HelixState, ptr @scalanative_GC_helix_state, i64 0, i32 6), align 8, !invariant.load !0
  %a1 = add i64 %base1, %s1
  %ne1 = icmp ne i32 0, %r1
  %mk1 = sext i1 %ne1 to i64
  %and1 = and i64 %mk1, %a1
  %d1 = inttoptr i64 %and1 to ptr
  %evac = load i8, ptr @scalanative_GC_helix_state, align 1
  %cond = icmp ne i8 %evac, 0
  br i1 %cond, label %cold1, label %merge1
cold1:
  %fwd1 = call ptr @scalanative_GC_helix_load_barrier(ptr %d1, ptr nonnull %slot)
  br label %merge1
merge1:
  %m1 = phi ptr [ %d1, %entry ], [ %fwd1, %cold1 ]
  %r2 = load i32, ptr %slot, align 4
  %z2 = zext i32 %r2 to i64
  %s2 = shl nuw nsw i64 %z2, 3
  %base2 = load i64, ptr getelementptr inbounds (%HelixState, ptr @scalanative_GC_helix_state, i64 0, i32 6), align 8, !invariant.load !0
  %a2 = add i64 %s2, %base2
  %ne2 = icmp ne i32 %r2, 0
  %mk2 = sext i1 %ne2 to i64
  %and2 = and i64 %a2, %mk2
  %d2 = inttoptr i64 %and2 to ptr
  br i1 %cond, label %cold2, label %merge2
cold2:
  %fwd2 = call ptr @scalanative_GC_helix_load_barrier(ptr %d2, ptr nonnull %slot)
  br label %merge2
merge2:
  %m2 = phi ptr [ %d2, %merge1 ], [ %fwd2, %cold2 ]
  %val1 = load i64, ptr %m1, align 8
  %val2 = load i64, ptr %m2, align 8
  %sum = add i64 %val1, %val2
  ret i64 %sum
}

; 13b. Positive: zero-based compressed ref, which has no base and no null test
define i64 @lb_cref_zero_base_dup_pos(ptr %slot, i32 %other) gc "statepoint-example" {
entry:
  %r1 = load i32, ptr %slot, align 4
  %z1 = zext i32 %r1 to i64
  %s1 = shl nuw nsw i64 %z1, 3
  %d1 = inttoptr i64 %s1 to ptr
  %evac = load i8, ptr @scalanative_GC_helix_state, align 1
  %cond = icmp ne i8 %evac, 0
  br i1 %cond, label %cold1, label %merge1
cold1:
  %fwd1 = call ptr @scalanative_GC_helix_load_barrier(ptr %d1, ptr nonnull %slot)
  br label %merge1
merge1:
  %m1 = phi ptr [ %d1, %entry ], [ %fwd1, %cold1 ]
  %r2 = load i32, ptr %slot, align 4
  %z2 = zext i32 %r2 to i64
  %s2 = shl nuw nsw i64 %z2, 3
  %d2 = inttoptr i64 %s2 to ptr
  br i1 %cond, label %cold2, label %merge2
cold2:
  %fwd2 = call ptr @scalanative_GC_helix_load_barrier(ptr %d2, ptr nonnull %slot)
  br label %merge2
merge2:
  %m2 = phi ptr [ %d2, %merge1 ], [ %fwd2, %cold2 ]
  %val1 = load i64, ptr %m1, align 8
  %val2 = load i64, ptr %m2, align 8
  %sum = add i64 %val1, %val2
  ret i64 %sum
}

; 13c. Negative: the same with a store to the slot in between
define i64 @lb_cref_zero_base_store_neg(ptr %slot, i32 %other) gc "statepoint-example" {
entry:
  %r1 = load i32, ptr %slot, align 4
  %z1 = zext i32 %r1 to i64
  %s1 = shl nuw nsw i64 %z1, 3
  %d1 = inttoptr i64 %s1 to ptr
  %evac = load i8, ptr @scalanative_GC_helix_state, align 1
  %cond = icmp ne i8 %evac, 0
  br i1 %cond, label %cold1, label %merge1
cold1:
  %fwd1 = call ptr @scalanative_GC_helix_load_barrier(ptr %d1, ptr nonnull %slot)
  br label %merge1
merge1:
  %m1 = phi ptr [ %d1, %entry ], [ %fwd1, %cold1 ]
  store i32 %other, ptr %slot, align 4
  %r2 = load i32, ptr %slot, align 4
  %z2 = zext i32 %r2 to i64
  %s2 = shl nuw nsw i64 %z2, 3
  %d2 = inttoptr i64 %s2 to ptr
  br i1 %cond, label %cold2, label %merge2
cold2:
  %fwd2 = call ptr @scalanative_GC_helix_load_barrier(ptr %d2, ptr nonnull %slot)
  br label %merge2
merge2:
  %m2 = phi ptr [ %d2, %merge1 ], [ %fwd2, %cold2 ]
  %val1 = load i64, ptr %m1, align 8
  %val2 = load i64, ptr %m2, align 8
  %sum = add i64 %val1, %val2
  ret i64 %sum
}

; 14. Positive: Compressed-ref null-check-only LB
define i1 @lb_cref_nullcheck_pos(ptr %slot) gc "statepoint-example" {
entry:
  %r = load i32, ptr %slot, align 4
  %z = zext i32 %r to i64
  %s = shl nuw nsw i64 %z, 3
  %base = load i64, ptr getelementptr inbounds (%HelixState, ptr @scalanative_GC_helix_state, i64 0, i32 6), align 8, !invariant.load !0
  %a = add i64 %s, %base
  %n = icmp eq i32 %r, 0
  %p = inttoptr i64 %a to ptr
  %d = select i1 %n, ptr null, ptr %p
  %evac = load i8, ptr @scalanative_GC_helix_state, align 1
  %cond = icmp ne i8 %evac, 0
  br i1 %cond, label %cold, label %merge
cold:
  %fwd = call ptr @scalanative_GC_helix_load_barrier(ptr %d, ptr nonnull %slot)
  br label %merge
merge:
  %res = phi ptr [ %d, %entry ], [ %fwd, %cold ]
  %is_null = icmp eq ptr %res, null
  ret i1 %is_null
}

; 15. Negative: Compressed-ref dup LB across safepoint MUST preserve both
define i64 @lb_cref_dup_safepoint_neg(ptr %slot) gc "statepoint-example" {
entry:
  %r1 = load i32, ptr %slot, align 4
  %z1 = zext i32 %r1 to i64
  %s1 = shl nuw nsw i64 %z1, 3
  %base = load i64, ptr getelementptr inbounds (%HelixState, ptr @scalanative_GC_helix_state, i64 0, i32 6), align 8, !invariant.load !0
  %a1 = add i64 %s1, %base
  %n1 = icmp eq i32 %r1, 0
  %p1 = inttoptr i64 %a1 to ptr
  %d1 = select i1 %n1, ptr null, ptr %p1
  %evac = load i8, ptr @scalanative_GC_helix_state, align 1
  %cond = icmp ne i8 %evac, 0
  br i1 %cond, label %cold1, label %merge1
cold1:
  %fwd1 = call ptr @scalanative_GC_helix_load_barrier(ptr %d1, ptr nonnull %slot)
  br label %merge1
merge1:
  %m1 = phi ptr [ %d1, %entry ], [ %fwd1, %cold1 ]
  call void @may_gc()
  %r2 = load i32, ptr %slot, align 4
  %z2 = zext i32 %r2 to i64
  %s2 = shl nuw nsw i64 %z2, 3
  %a2 = add i64 %s2, %base
  %n2 = icmp eq i32 %r2, 0
  %p2 = inttoptr i64 %a2 to ptr
  %d2 = select i1 %n2, ptr null, ptr %p2
  br i1 %cond, label %cold2, label %merge2
cold2:
  %fwd2 = call ptr @scalanative_GC_helix_load_barrier(ptr %d2, ptr nonnull %slot)
  br label %merge2
merge2:
  %m2 = phi ptr [ %d2, %merge1 ], [ %fwd2, %cold2 ]
  %val1 = load i64, ptr %m1, align 8
  %val2 = load i64, ptr %m2, align 8
  %sum = add i64 %val1, %val2
  ret i64 %sum
}

; 16. Negative: Compressed-ref dup LB across aliasing store MUST preserve both
define i64 @lb_cref_dup_store_neg(ptr %slot, ptr %other) gc "statepoint-example" {
entry:
  %r1 = load i32, ptr %slot, align 4
  %z1 = zext i32 %r1 to i64
  %s1 = shl nuw nsw i64 %z1, 3
  %base = load i64, ptr getelementptr inbounds (%HelixState, ptr @scalanative_GC_helix_state, i64 0, i32 6), align 8, !invariant.load !0
  %a1 = add i64 %s1, %base
  %n1 = icmp eq i32 %r1, 0
  %p1 = inttoptr i64 %a1 to ptr
  %d1 = select i1 %n1, ptr null, ptr %p1
  %evac = load i8, ptr @scalanative_GC_helix_state, align 1
  %cond = icmp ne i8 %evac, 0
  br i1 %cond, label %cold1, label %merge1
cold1:
  %fwd1 = call ptr @scalanative_GC_helix_load_barrier(ptr %d1, ptr nonnull %slot)
  br label %merge1
merge1:
  %m1 = phi ptr [ %d1, %entry ], [ %fwd1, %cold1 ]
  store i32 0, ptr %other, align 4
  %r2 = load i32, ptr %slot, align 4
  %z2 = zext i32 %r2 to i64
  %s2 = shl nuw nsw i64 %z2, 3
  %a2 = add i64 %s2, %base
  %n2 = icmp eq i32 %r2, 0
  %p2 = inttoptr i64 %a2 to ptr
  %d2 = select i1 %n2, ptr null, ptr %p2
  br i1 %cond, label %cold2, label %merge2
cold2:
  %fwd2 = call ptr @scalanative_GC_helix_load_barrier(ptr %d2, ptr nonnull %slot)
  br label %merge2
merge2:
  %m2 = phi ptr [ %d2, %merge1 ], [ %fwd2, %cold2 ]
  %val1 = load i64, ptr %m1, align 8
  %val2 = load i64, ptr %m2, align 8
  %sum = add i64 %val1, %val2
  ret i64 %sum
}

; 17. Negative: Compressed-ref dup LB with different slot MUST preserve both
define i64 @lb_cref_diff_slot_neg(ptr %slot1, ptr %slot2) gc "statepoint-example" {
entry:
  %r1 = load i32, ptr %slot1, align 4
  %z1 = zext i32 %r1 to i64
  %s1 = shl nuw nsw i64 %z1, 3
  %base = load i64, ptr getelementptr inbounds (%HelixState, ptr @scalanative_GC_helix_state, i64 0, i32 6), align 8, !invariant.load !0
  %a1 = add i64 %s1, %base
  %n1 = icmp eq i32 %r1, 0
  %p1 = inttoptr i64 %a1 to ptr
  %d1 = select i1 %n1, ptr null, ptr %p1
  %evac = load i8, ptr @scalanative_GC_helix_state, align 1
  %cond = icmp ne i8 %evac, 0
  br i1 %cond, label %cold1, label %merge1
cold1:
  %fwd1 = call ptr @scalanative_GC_helix_load_barrier(ptr %d1, ptr nonnull %slot1)
  br label %merge1
merge1:
  %m1 = phi ptr [ %d1, %entry ], [ %fwd1, %cold1 ]
  %r2 = load i32, ptr %slot2, align 4
  %z2 = zext i32 %r2 to i64
  %s2 = shl nuw nsw i64 %z2, 3
  %a2 = add i64 %s2, %base
  %n2 = icmp eq i32 %r2, 0
  %p2 = inttoptr i64 %a2 to ptr
  %d2 = select i1 %n2, ptr null, ptr %p2
  br i1 %cond, label %cold2, label %merge2
cold2:
  %fwd2 = call ptr @scalanative_GC_helix_load_barrier(ptr %d2, ptr nonnull %slot2)
  br label %merge2
merge2:
  %m2 = phi ptr [ %d2, %merge1 ], [ %fwd2, %cold2 ]
  %val1 = load i64, ptr %m1, align 8
  %val2 = load i64, ptr %m2, align 8
  %sum = add i64 %val1, %val2
  ret i64 %sum
}

; 18. Negative: Compressed-ref dup LB with different base MUST preserve both
define i64 @lb_cref_diff_base_neg(ptr %slot, i64 %base1, i64 %base2) gc "statepoint-example" {
entry:
  %r1 = load i32, ptr %slot, align 4
  %z1 = zext i32 %r1 to i64
  %s1 = shl nuw nsw i64 %z1, 3
  %a1 = add i64 %s1, %base1
  %n1 = icmp eq i32 %r1, 0
  %p1 = inttoptr i64 %a1 to ptr
  %d1 = select i1 %n1, ptr null, ptr %p1
  %evac = load i8, ptr @scalanative_GC_helix_state, align 1
  %cond = icmp ne i8 %evac, 0
  br i1 %cond, label %cold1, label %merge1
cold1:
  %fwd1 = call ptr @scalanative_GC_helix_load_barrier(ptr %d1, ptr nonnull %slot)
  br label %merge1
merge1:
  %m1 = phi ptr [ %d1, %entry ], [ %fwd1, %cold1 ]
  %r2 = load i32, ptr %slot, align 4
  %z2 = zext i32 %r2 to i64
  %s2 = shl nuw nsw i64 %z2, 3
  %a2 = add i64 %s2, %base2
  %n2 = icmp eq i32 %r2, 0
  %p2 = inttoptr i64 %a2 to ptr
  %d2 = select i1 %n2, ptr null, ptr %p2
  br i1 %cond, label %cold2, label %merge2
cold2:
  %fwd2 = call ptr @scalanative_GC_helix_load_barrier(ptr %d2, ptr nonnull %slot)
  br label %merge2
merge2:
  %m2 = phi ptr [ %d2, %merge1 ], [ %fwd2, %cold2 ]
  %val1 = load i64, ptr %m1, align 8
  %val2 = load i64, ptr %m2, align 8
  %sum = add i64 %val1, %val2
  ret i64 %sum
}

; 19. P0 Negative: store to slot between %r1 load and first LB MUST preserve both
define i64 @lb_cref_store_before_first_lb_neg(ptr %slot, i32 %encB) gc "statepoint-example" {
entry:
  %r1 = load i32, ptr %slot, align 4
  %z1 = zext i32 %r1 to i64
  %s1 = shl nuw nsw i64 %z1, 3
  %base = load i64, ptr getelementptr inbounds (%HelixState, ptr @scalanative_GC_helix_state, i64 0, i32 6), align 8, !invariant.load !0
  %a1 = add i64 %s1, %base
  %n1 = icmp eq i32 %r1, 0
  %p1 = inttoptr i64 %a1 to ptr
  %d1 = select i1 %n1, ptr null, ptr %p1
  store i32 %encB, ptr %slot, align 4
  %evac = load i8, ptr @scalanative_GC_helix_state, align 1
  %cond = icmp ne i8 %evac, 0
  br i1 %cond, label %cold1, label %merge1
cold1:
  %fwd1 = call ptr @scalanative_GC_helix_load_barrier(ptr %d1, ptr nonnull %slot)
  br label %merge1
merge1:
  %m1 = phi ptr [ %d1, %entry ], [ %fwd1, %cold1 ]
  %r2 = load i32, ptr %slot, align 4
  %z2 = zext i32 %r2 to i64
  %s2 = shl nuw nsw i64 %z2, 3
  %a2 = add i64 %s2, %base
  %n2 = icmp eq i32 %r2, 0
  %p2 = inttoptr i64 %a2 to ptr
  %d2 = select i1 %n2, ptr null, ptr %p2
  br i1 %cond, label %cold2, label %merge2
cold2:
  %fwd2 = call ptr @scalanative_GC_helix_load_barrier(ptr %d2, ptr nonnull %slot)
  br label %merge2
merge2:
  %m2 = phi ptr [ %d2, %merge1 ], [ %fwd2, %cold2 ]
  %val1 = load i64, ptr %m1, align 8
  %val2 = load i64, ptr %m2, align 8
  %sum = add i64 %val1, %val2
  ret i64 %sum
}

; 20. P1 Negative: wrong/inverted select predicate for field 6/7 dynamic base
define i64 @lb_cref_dyn_base_wrong_pred_neg(ptr %slot) gc "statepoint-example" {
entry:
  %r1 = load i32, ptr %slot, align 4
  %z1 = zext i32 %r1 to i64
  %s1 = shl nuw nsw i64 %z1, 3
  %h1 = load i64, ptr getelementptr inbounds (%HelixState, ptr @scalanative_GC_helix_state, i64 0, i32 6), align 8, !invariant.load !0
  %st1 = load i64, ptr getelementptr inbounds (%HelixState, ptr @scalanative_GC_helix_state, i64 0, i32 7), align 8, !invariant.load !0
  %c1 = icmp ult i32 %r1, -134217728
  %b1 = select i1 %c1, i64 %st1, i64 %h1
  %a1 = add i64 %s1, %b1
  %n1 = icmp eq i32 %r1, 0
  %p1 = inttoptr i64 %a1 to ptr
  %d1 = select i1 %n1, ptr null, ptr %p1
  %evac = load i8, ptr @scalanative_GC_helix_state, align 1
  %cond = icmp ne i8 %evac, 0
  br i1 %cond, label %cold1, label %merge1
cold1:
  %fwd1 = call ptr @scalanative_GC_helix_load_barrier(ptr %d1, ptr nonnull %slot)
  br label %merge1
merge1:
  %m1 = phi ptr [ %d1, %entry ], [ %fwd1, %cold1 ]
  %r2 = load i32, ptr %slot, align 4
  %z2 = zext i32 %r2 to i64
  %s2 = shl nuw nsw i64 %z2, 3
  %c2 = icmp ult i32 %r2, -134217728
  %b2 = select i1 %c2, i64 %st1, i64 %h1
  %a2 = add i64 %s2, %b2
  %n2 = icmp eq i32 %r2, 0
  %p2 = inttoptr i64 %a2 to ptr
  %d2 = select i1 %n2, ptr null, ptr %p2
  br i1 %cond, label %cold2, label %merge2
cold2:
  %fwd2 = call ptr @scalanative_GC_helix_load_barrier(ptr %d2, ptr nonnull %slot)
  br label %merge2
merge2:
  %m2 = phi ptr [ %d2, %merge1 ], [ %fwd2, %cold2 ]
  %val1 = load i64, ptr %m1, align 8
  %val2 = load i64, ptr %m2, align 8
  %sum = add i64 %val1, %val2
  ret i64 %sum
}

; 21. P1 Negative: wrong threshold for field 6/7 dynamic base
define i64 @lb_cref_dyn_base_wrong_thresh_neg(ptr %slot) gc "statepoint-example" {
entry:
  %r1 = load i32, ptr %slot, align 4
  %z1 = zext i32 %r1 to i64
  %s1 = shl nuw nsw i64 %z1, 3
  %h1 = load i64, ptr getelementptr inbounds (%HelixState, ptr @scalanative_GC_helix_state, i64 0, i32 6), align 8, !invariant.load !0
  %st1 = load i64, ptr getelementptr inbounds (%HelixState, ptr @scalanative_GC_helix_state, i64 0, i32 7), align 8, !invariant.load !0
  %c1 = icmp ugt i32 %r1, 100
  %b1 = select i1 %c1, i64 %st1, i64 %h1
  %a1 = add i64 %s1, %b1
  %n1 = icmp eq i32 %r1, 0
  %p1 = inttoptr i64 %a1 to ptr
  %d1 = select i1 %n1, ptr null, ptr %p1
  %evac = load i8, ptr @scalanative_GC_helix_state, align 1
  %cond = icmp ne i8 %evac, 0
  br i1 %cond, label %cold1, label %merge1
cold1:
  %fwd1 = call ptr @scalanative_GC_helix_load_barrier(ptr %d1, ptr nonnull %slot)
  br label %merge1
merge1:
  %m1 = phi ptr [ %d1, %entry ], [ %fwd1, %cold1 ]
  %r2 = load i32, ptr %slot, align 4
  %z2 = zext i32 %r2 to i64
  %s2 = shl nuw nsw i64 %z2, 3
  %c2 = icmp ugt i32 %r2, 100
  %b2 = select i1 %c2, i64 %st1, i64 %h1
  %a2 = add i64 %s2, %b2
  %n2 = icmp eq i32 %r2, 0
  %p2 = inttoptr i64 %a2 to ptr
  %d2 = select i1 %n2, ptr null, ptr %p2
  br i1 %cond, label %cold2, label %merge2
cold2:
  %fwd2 = call ptr @scalanative_GC_helix_load_barrier(ptr %d2, ptr nonnull %slot)
  br label %merge2
merge2:
  %m2 = phi ptr [ %d2, %merge1 ], [ %fwd2, %cold2 ]
  %val1 = load i64, ptr %m1, align 8
  %val2 = load i64, ptr %m2, align 8
  %sum = add i64 %val1, %val2
  ret i64 %sum
}

; 22. P1 Negative: i16 vs i32 load width MUST preserve both
define i64 @lb_cref_i16_vs_i32_neg(ptr %slot) gc "statepoint-example" {
entry:
  %r1 = load i16, ptr %slot, align 2
  %z1 = zext i16 %r1 to i64
  %s1 = shl nuw nsw i64 %z1, 3
  %base = load i64, ptr getelementptr inbounds (%HelixState, ptr @scalanative_GC_helix_state, i64 0, i32 6), align 8, !invariant.load !0
  %a1 = add i64 %s1, %base
  %n1 = icmp eq i16 %r1, 0
  %p1 = inttoptr i64 %a1 to ptr
  %d1 = select i1 %n1, ptr null, ptr %p1
  %evac = load i8, ptr @scalanative_GC_helix_state, align 1
  %cond = icmp ne i8 %evac, 0
  br i1 %cond, label %cold1, label %merge1
cold1:
  %fwd1 = call ptr @scalanative_GC_helix_load_barrier(ptr %d1, ptr nonnull %slot)
  br label %merge1
merge1:
  %m1 = phi ptr [ %d1, %entry ], [ %fwd1, %cold1 ]
  %r2 = load i32, ptr %slot, align 4
  %z2 = zext i32 %r2 to i64
  %s2 = shl nuw nsw i64 %z2, 3
  %a2 = add i64 %s2, %base
  %n2 = icmp eq i32 %r2, 0
  %p2 = inttoptr i64 %a2 to ptr
  %d2 = select i1 %n2, ptr null, ptr %p2
  br i1 %cond, label %cold2, label %merge2
cold2:
  %fwd2 = call ptr @scalanative_GC_helix_load_barrier(ptr %d2, ptr nonnull %slot)
  br label %merge2
merge2:
  %m2 = phi ptr [ %d2, %merge1 ], [ %fwd2, %cold2 ]
  %val1 = load i64, ptr %m1, align 8
  %val2 = load i64, ptr %m2, align 8
  %sum = add i64 %val1, %val2
  ret i64 %sum
}

; 23. P2 Negative: sext instead of zext MUST preserve both
define i64 @lb_cref_sext_ref_neg(ptr %slot) gc "statepoint-example" {
entry:
  %r1 = load i32, ptr %slot, align 4
  %z1 = sext i32 %r1 to i64
  %s1 = shl i64 %z1, 3
  %base = load i64, ptr getelementptr inbounds (%HelixState, ptr @scalanative_GC_helix_state, i64 0, i32 6), align 8, !invariant.load !0
  %a1 = add i64 %s1, %base
  %n1 = icmp eq i32 %r1, 0
  %p1 = inttoptr i64 %a1 to ptr
  %d1 = select i1 %n1, ptr null, ptr %p1
  %evac = load i8, ptr @scalanative_GC_helix_state, align 1
  %cond = icmp ne i8 %evac, 0
  br i1 %cond, label %cold1, label %merge1
cold1:
  %fwd1 = call ptr @scalanative_GC_helix_load_barrier(ptr %d1, ptr nonnull %slot)
  br label %merge1
merge1:
  %m1 = phi ptr [ %d1, %entry ], [ %fwd1, %cold1 ]
  %r2 = load i32, ptr %slot, align 4
  %z2 = sext i32 %r2 to i64
  %s2 = shl i64 %z2, 3
  %a2 = add i64 %s2, %base
  %n2 = icmp eq i32 %r2, 0
  %p2 = inttoptr i64 %a2 to ptr
  %d2 = select i1 %n2, ptr null, ptr %p2
  br i1 %cond, label %cold2, label %merge2
cold2:
  %fwd2 = call ptr @scalanative_GC_helix_load_barrier(ptr %d2, ptr nonnull %slot)
  br label %merge2
merge2:
  %m2 = phi ptr [ %d2, %merge1 ], [ %fwd2, %cold2 ]
  %val1 = load i64, ptr %m1, align 8
  %val2 = load i64, ptr %m2, align 8
  %sum = add i64 %val1, %val2
  ret i64 %sum
}

; 24. P2 Negative: volatile slot load MUST preserve both
define i64 @lb_cref_volatile_load_neg(ptr %slot) gc "statepoint-example" {
entry:
  %r1 = load volatile i32, ptr %slot, align 4
  %z1 = zext i32 %r1 to i64
  %s1 = shl nuw nsw i64 %z1, 3
  %base = load i64, ptr getelementptr inbounds (%HelixState, ptr @scalanative_GC_helix_state, i64 0, i32 6), align 8, !invariant.load !0
  %a1 = add i64 %s1, %base
  %n1 = icmp eq i32 %r1, 0
  %p1 = inttoptr i64 %a1 to ptr
  %d1 = select i1 %n1, ptr null, ptr %p1
  %evac = load i8, ptr @scalanative_GC_helix_state, align 1
  %cond = icmp ne i8 %evac, 0
  br i1 %cond, label %cold1, label %merge1
cold1:
  %fwd1 = call ptr @scalanative_GC_helix_load_barrier(ptr %d1, ptr nonnull %slot)
  br label %merge1
merge1:
  %m1 = phi ptr [ %d1, %entry ], [ %fwd1, %cold1 ]
  %r2 = load volatile i32, ptr %slot, align 4
  %z2 = zext i32 %r2 to i64
  %s2 = shl nuw nsw i64 %z2, 3
  %a2 = add i64 %s2, %base
  %n2 = icmp eq i32 %r2, 0
  %p2 = inttoptr i64 %a2 to ptr
  %d2 = select i1 %n2, ptr null, ptr %p2
  br i1 %cond, label %cold2, label %merge2
cold2:
  %fwd2 = call ptr @scalanative_GC_helix_load_barrier(ptr %d2, ptr nonnull %slot)
  br label %merge2
merge2:
  %m2 = phi ptr [ %d2, %merge1 ], [ %fwd2, %cold2 ]
  %val1 = load i64, ptr %m1, align 8
  %val2 = load i64, ptr %m2, align 8
  %sum = add i64 %val1, %val2
  ret i64 %sum
}

; 25. P2 Negative: atomic slot load MUST preserve both
define i64 @lb_cref_atomic_load_neg(ptr %slot) gc "statepoint-example" {
entry:
  %r1 = load atomic i32, ptr %slot monotonic, align 4
  %z1 = zext i32 %r1 to i64
  %s1 = shl nuw nsw i64 %z1, 3
  %base = load i64, ptr getelementptr inbounds (%HelixState, ptr @scalanative_GC_helix_state, i64 0, i32 6), align 8, !invariant.load !0
  %a1 = add i64 %s1, %base
  %n1 = icmp eq i32 %r1, 0
  %p1 = inttoptr i64 %a1 to ptr
  %d1 = select i1 %n1, ptr null, ptr %p1
  %evac = load i8, ptr @scalanative_GC_helix_state, align 1
  %cond = icmp ne i8 %evac, 0
  br i1 %cond, label %cold1, label %merge1
cold1:
  %fwd1 = call ptr @scalanative_GC_helix_load_barrier(ptr %d1, ptr nonnull %slot)
  br label %merge1
merge1:
  %m1 = phi ptr [ %d1, %entry ], [ %fwd1, %cold1 ]
  %r2 = load atomic i32, ptr %slot monotonic, align 4
  %z2 = zext i32 %r2 to i64
  %s2 = shl nuw nsw i64 %z2, 3
  %a2 = add i64 %s2, %base
  %n2 = icmp eq i32 %r2, 0
  %p2 = inttoptr i64 %a2 to ptr
  %d2 = select i1 %n2, ptr null, ptr %p2
  br i1 %cond, label %cold2, label %merge2
cold2:
  %fwd2 = call ptr @scalanative_GC_helix_load_barrier(ptr %d2, ptr nonnull %slot)
  br label %merge2
merge2:
  %m2 = phi ptr [ %d2, %merge1 ], [ %fwd2, %cold2 ]
  %val1 = load i64, ptr %m1, align 8
  %val2 = load i64, ptr %m2, align 8
  %sum = add i64 %val1, %val2
  ret i64 %sum
}

; 26. P2 Negative: non-gc-leaf-function pinRefReg asm MUST clear cache
define i64 @lb_cref_nonleaf_pin_neg(ptr %slot) gc "statepoint-example" {
entry:
  %r1 = load i32, ptr %slot, align 4
  %z1 = zext i32 %r1 to i64
  %s1 = shl nuw nsw i64 %z1, 3
  %base = load i64, ptr getelementptr inbounds (%HelixState, ptr @scalanative_GC_helix_state, i64 0, i32 6), align 8, !invariant.load !0
  %a1 = add i64 %s1, %base
  %n1 = icmp eq i32 %r1, 0
  %p1 = inttoptr i64 %a1 to ptr
  %d1 = select i1 %n1, ptr null, ptr %p1
  %evac = load i8, ptr @scalanative_GC_helix_state, align 1
  %cond = icmp ne i8 %evac, 0
  br i1 %cond, label %cold1, label %merge1
cold1:
  %fwd1 = call ptr @scalanative_GC_helix_load_barrier(ptr %d1, ptr nonnull %slot)
  br label %merge1
merge1:
  %m1 = phi ptr [ %d1, %entry ], [ %fwd1, %cold1 ]
  %pin = call ptr asm sideeffect "", "=r,0"(ptr %m1) nounwind memory(inaccessiblemem: readwrite)
  %r2 = load i32, ptr %slot, align 4
  %z2 = zext i32 %r2 to i64
  %s2 = shl nuw nsw i64 %z2, 3
  %a2 = add i64 %s2, %base
  %n2 = icmp eq i32 %r2, 0
  %p2 = inttoptr i64 %a2 to ptr
  %d2 = select i1 %n2, ptr null, ptr %p2
  br i1 %cond, label %cold2, label %merge2
cold2:
  %fwd2 = call ptr @scalanative_GC_helix_load_barrier(ptr %d2, ptr nonnull %slot)
  br label %merge2
merge2:
  %m2 = phi ptr [ %d2, %merge1 ], [ %fwd2, %cold2 ]
  %val1 = load i64, ptr %pin, align 8
  %val2 = load i64, ptr %m2, align 8
  %sum = add i64 %val1, %val2
  ret i64 %sum
}

; 27. P2 Negative: non-empty asm string / wrong constraint MUST clear cache
define i64 @lb_cref_wrong_asm_neg(ptr %slot) gc "statepoint-example" {
entry:
  %r1 = load i32, ptr %slot, align 4
  %z1 = zext i32 %r1 to i64
  %s1 = shl nuw nsw i64 %z1, 3
  %base = load i64, ptr getelementptr inbounds (%HelixState, ptr @scalanative_GC_helix_state, i64 0, i32 6), align 8, !invariant.load !0
  %a1 = add i64 %s1, %base
  %n1 = icmp eq i32 %r1, 0
  %p1 = inttoptr i64 %a1 to ptr
  %d1 = select i1 %n1, ptr null, ptr %p1
  %evac = load i8, ptr @scalanative_GC_helix_state, align 1
  %cond = icmp ne i8 %evac, 0
  br i1 %cond, label %cold1, label %merge1
cold1:
  %fwd1 = call ptr @scalanative_GC_helix_load_barrier(ptr %d1, ptr nonnull %slot)
  br label %merge1
merge1:
  %m1 = phi ptr [ %d1, %entry ], [ %fwd1, %cold1 ]
  %pin = call ptr asm sideeffect "nop", "=r,0"(ptr %m1) nounwind memory(inaccessiblemem: readwrite) "gc-leaf-function"
  %r2 = load i32, ptr %slot, align 4
  %z2 = zext i32 %r2 to i64
  %s2 = shl nuw nsw i64 %z2, 3
  %a2 = add i64 %s2, %base
  %n2 = icmp eq i32 %r2, 0
  %p2 = inttoptr i64 %a2 to ptr
  %d2 = select i1 %n2, ptr null, ptr %p2
  br i1 %cond, label %cold2, label %merge2
cold2:
  %fwd2 = call ptr @scalanative_GC_helix_load_barrier(ptr %d2, ptr nonnull %slot)
  br label %merge2
merge2:
  %m2 = phi ptr [ %d2, %merge1 ], [ %fwd2, %cold2 ]
  %val1 = load i64, ptr %pin, align 8
  %val2 = load i64, ptr %m2, align 8
  %sum = add i64 %val1, %val2
  ret i64 %sum
}

; 28. P2 Negative: select with non-null arm MUST preserve both
define i64 @lb_cref_select_nonnull_neg(ptr %slot, ptr %fallback) gc "statepoint-example" {
entry:
  %r1 = load i32, ptr %slot, align 4
  %z1 = zext i32 %r1 to i64
  %s1 = shl nuw nsw i64 %z1, 3
  %base = load i64, ptr getelementptr inbounds (%HelixState, ptr @scalanative_GC_helix_state, i64 0, i32 6), align 8, !invariant.load !0
  %a1 = add i64 %s1, %base
  %n1 = icmp eq i32 %r1, 0
  %p1 = inttoptr i64 %a1 to ptr
  %d1 = select i1 %n1, ptr %fallback, ptr %p1
  %evac = load i8, ptr @scalanative_GC_helix_state, align 1
  %cond = icmp ne i8 %evac, 0
  br i1 %cond, label %cold1, label %merge1
cold1:
  %fwd1 = call ptr @scalanative_GC_helix_load_barrier(ptr %d1, ptr nonnull %slot)
  br label %merge1
merge1:
  %m1 = phi ptr [ %d1, %entry ], [ %fwd1, %cold1 ]
  %r2 = load i32, ptr %slot, align 4
  %z2 = zext i32 %r2 to i64
  %s2 = shl nuw nsw i64 %z2, 3
  %a2 = add i64 %s2, %base
  %n2 = icmp eq i32 %r2, 0
  %p2 = inttoptr i64 %a2 to ptr
  %d2 = select i1 %n2, ptr %fallback, ptr %p2
  br i1 %cond, label %cold2, label %merge2
cold2:
  %fwd2 = call ptr @scalanative_GC_helix_load_barrier(ptr %d2, ptr nonnull %slot)
  br label %merge2
merge2:
  %m2 = phi ptr [ %d2, %merge1 ], [ %fwd2, %cold2 ]
  %val1 = load i64, ptr %m1, align 8
  %val2 = load i64, ptr %m2, align 8
  %sum = add i64 %val1, %val2
  ret i64 %sum
}

; 29. P2 Negative: shift != 3 MUST preserve both
define i64 @lb_cref_shift_4_neg(ptr %slot) gc "statepoint-example" {
entry:
  %r1 = load i32, ptr %slot, align 4
  %z1 = zext i32 %r1 to i64
  %s1 = shl nuw nsw i64 %z1, 4
  %base = load i64, ptr getelementptr inbounds (%HelixState, ptr @scalanative_GC_helix_state, i64 0, i32 6), align 8, !invariant.load !0
  %a1 = add i64 %s1, %base
  %n1 = icmp eq i32 %r1, 0
  %p1 = inttoptr i64 %a1 to ptr
  %d1 = select i1 %n1, ptr null, ptr %p1
  %evac = load i8, ptr @scalanative_GC_helix_state, align 1
  %cond = icmp ne i8 %evac, 0
  br i1 %cond, label %cold1, label %merge1
cold1:
  %fwd1 = call ptr @scalanative_GC_helix_load_barrier(ptr %d1, ptr nonnull %slot)
  br label %merge1
merge1:
  %m1 = phi ptr [ %d1, %entry ], [ %fwd1, %cold1 ]
  %r2 = load i32, ptr %slot, align 4
  %z2 = zext i32 %r2 to i64
  %s2 = shl nuw nsw i64 %z2, 4
  %a2 = add i64 %s2, %base
  %n2 = icmp eq i32 %r2, 0
  %p2 = inttoptr i64 %a2 to ptr
  %d2 = select i1 %n2, ptr null, ptr %p2
  br i1 %cond, label %cold2, label %merge2
cold2:
  %fwd2 = call ptr @scalanative_GC_helix_load_barrier(ptr %d2, ptr nonnull %slot)
  br label %merge2
merge2:
  %m2 = phi ptr [ %d2, %merge1 ], [ %fwd2, %cold2 ]
  %val1 = load i64, ptr %m1, align 8
  %val2 = load i64, ptr %m2, align 8
  %sum = add i64 %val1, %val2
  ret i64 %sum
}

; 30. Positive coverage: null-check-only LB with GCHelixPinRefReg between %res and icmp
define i1 @lb_cref_nullcheck_pin_pos(ptr %slot) gc "statepoint-example" {
entry:
  %r = load i32, ptr %slot, align 4
  %z = zext i32 %r to i64
  %s = shl nuw nsw i64 %z, 3
  %base = load i64, ptr getelementptr inbounds (%HelixState, ptr @scalanative_GC_helix_state, i64 0, i32 6), align 8, !invariant.load !0
  %a = add i64 %s, %base
  %n = icmp eq i32 %r, 0
  %p = inttoptr i64 %a to ptr
  %d = select i1 %n, ptr null, ptr %p
  %evac = load i8, ptr @scalanative_GC_helix_state, align 1
  %cond = icmp ne i8 %evac, 0
  br i1 %cond, label %cold, label %merge
cold:
  %fwd = call ptr @scalanative_GC_helix_load_barrier(ptr %d, ptr nonnull %slot)
  br label %merge
merge:
  %res = phi ptr [ %d, %entry ], [ %fwd, %cold ]
  %pin = call ptr asm sideeffect "", "=r,0"(ptr %res) nounwind memory(inaccessiblemem: readwrite) "gc-leaf-function"
  %is_null = icmp eq ptr %pin, null
  ret i1 %is_null
}

!0 = !{}
IR

HELIX_OPTIMIZER_STATS=1 HELIX_OPTIMIZER_VERIFY=1 "$OPT" \
  -load-pass-plugin="$PLUGIN" \
  -passes='default<O2>' \
  -S "$TMP_DIR/cases.ll" -o "$TMP_DIR/out.ll" 2> "$TMP_DIR/stats.txt"

cat "$TMP_DIR/stats.txt"

count_calls() {
  fn="$1"
  awk "/^define .*@${fn}\(/,/^}/" "$TMP_DIR/out.ll" | grep -cE 'call .*@scalanative_GC_helix_load_barrier' || true
}

check_eq() {
  name="$1"
  got="$2"
  want="$3"
  if [ "$got" -ne "$want" ]; then
    echo "FAIL: $name (got $got barrier calls, want $want)" >&2
    exit 1
  fi
  echo "PASS: $name ($got calls)"
}

check_eq lb_nullcheck_as0              "$(count_calls lb_nullcheck_as0)"              0
check_eq lb_nullcheck_nullguard_first  "$(count_calls lb_nullcheck_nullguard_first)"  0
check_eq lb_dup_across_card_store      "$(count_calls lb_dup_across_card_store)"      1
check_eq lb_dup_as0                    "$(count_calls lb_dup_as0)"                    1
check_eq lb_chained_same_val           "$(count_calls lb_chained_same_val)"           1
check_eq lb_dup_across_global_store    "$(count_calls lb_dup_across_global_store)"    1
check_eq lb_dup_across_safepoint_neg   "$(count_calls lb_dup_across_safepoint_neg)"   2
check_eq lb_dup_across_heap_store_neg  "$(count_calls lb_dup_across_heap_store_neg)"  2
check_eq lb_dup_across_state_store_neg "$(count_calls lb_dup_across_state_store_neg)" 2
check_eq lb_escaping_cmp_neg           "$(count_calls lb_escaping_cmp_neg)"           1
check_eq lb_3pred_real_use_neg         "$(count_calls lb_3pred_real_use_neg)"         2
check_eq lb_cref_select_dup_pos        "$(count_calls lb_cref_select_dup_pos)"        1
check_eq lb_cref_and_sext_dup_pos      "$(count_calls lb_cref_and_sext_dup_pos)"      1
check_eq lb_cref_zero_base_dup_pos     "$(count_calls lb_cref_zero_base_dup_pos)"     1
check_eq lb_cref_zero_base_store_neg   "$(count_calls lb_cref_zero_base_store_neg)"   2
check_eq lb_cref_nullcheck_pos         "$(count_calls lb_cref_nullcheck_pos)"         0
check_eq lb_cref_dup_safepoint_neg     "$(count_calls lb_cref_dup_safepoint_neg)"     2
check_eq lb_cref_dup_store_neg         "$(count_calls lb_cref_dup_store_neg)"         2
check_eq lb_cref_diff_slot_neg         "$(count_calls lb_cref_diff_slot_neg)"         2
check_eq lb_cref_diff_base_neg             "$(count_calls lb_cref_diff_base_neg)"             2
check_eq lb_cref_store_before_first_lb_neg "$(count_calls lb_cref_store_before_first_lb_neg)" 2
check_eq lb_cref_dyn_base_wrong_pred_neg   "$(count_calls lb_cref_dyn_base_wrong_pred_neg)"   2
check_eq lb_cref_dyn_base_wrong_thresh_neg "$(count_calls lb_cref_dyn_base_wrong_thresh_neg)" 2
check_eq lb_cref_i16_vs_i32_neg            "$(count_calls lb_cref_i16_vs_i32_neg)"            2
check_eq lb_cref_sext_ref_neg              "$(count_calls lb_cref_sext_ref_neg)"              2
check_eq lb_cref_volatile_load_neg         "$(count_calls lb_cref_volatile_load_neg)"         2
check_eq lb_cref_atomic_load_neg           "$(count_calls lb_cref_atomic_load_neg)"           2
check_eq lb_cref_nonleaf_pin_neg           "$(count_calls lb_cref_nonleaf_pin_neg)"           2
check_eq lb_cref_wrong_asm_neg             "$(count_calls lb_cref_wrong_asm_neg)"             2
check_eq lb_cref_select_nonnull_neg        "$(count_calls lb_cref_select_nonnull_neg)"        2
check_eq lb_cref_shift_4_neg               "$(count_calls lb_cref_shift_4_neg)"               2
check_eq lb_cref_nullcheck_pin_pos         "$(count_calls lb_cref_nullcheck_pin_pos)"         0

grep -q 'VERIFY FAIL' "$TMP_DIR/stats.txt" && { echo "FAIL: verifier error" >&2; exit 1; }
grep -q 'lb_elided_nullcheck=4' "$TMP_DIR/stats.txt" || { echo "FAIL: expected lb_elided_nullcheck=4" >&2; exit 1; }
grep -q 'lb_elided_dup=7' "$TMP_DIR/stats.txt" || { echo "FAIL: expected lb_elided_dup=6" >&2; exit 1; }

echo "ALL PASS"

# ---------------------------------------------------------------------------
# RPO multi-predecessor acyclic merge propagation tests (non-vacuous under -O2)
# ---------------------------------------------------------------------------
cat > "$TMP_DIR/rpo_merge.ll" <<'RPO_IR'
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

%HelixState = type { i8, i8, i8, i8, i64, i64, i64, i64, ptr, ptr, ptr }
@scalanative_GC_helix_state = external global %HelixState

declare ptr @scalanative_GC_helix_load_barrier(ptr, ptr)
declare void @may_safepoint()
declare ptr @combine_ptrs(ptr, ptr) nounwind memory(none) "gc-leaf-function"
declare i32 @read_left(ptr) nounwind memory(read) "gc-leaf-function"
declare i32 @read_right(ptr) nounwind memory(read) "gc-leaf-function"
declare i32 @read_a0(ptr) nounwind memory(read) "gc-leaf-function"
declare i32 @read_a1(ptr) nounwind memory(read) "gc-leaf-function"
declare i32 @read_a2(ptr) nounwind memory(read) "gc-leaf-function"
declare i32 @read_a3(ptr) nounwind memory(read) "gc-leaf-function"
declare i32 @read_a4(ptr) nounwind memory(read) "gc-leaf-function"
declare i32 @read_a5(ptr) nounwind memory(read) "gc-leaf-function"
declare i32 @read_a6(ptr) nounwind memory(read) "gc-leaf-function"
declare i32 @read_a7(ptr) nounwind memory(read) "gc-leaf-function"
declare i32 @read_a8(ptr) nounwind memory(read) "gc-leaf-function"

; 1. Positive: duplicate LB across an acyclic if/else merge with clean arms.
define ptr @lb_dup_across_acyclic_merge_pos(ptr %slot, ptr %v, ptr %ro, i1 %br_cond, i1 %evac1, i1 %evac2) {
entry:
  br i1 %evac1, label %cold1, label %merge1
cold1:
  %f1 = call ptr @scalanative_GC_helix_load_barrier(ptr %v, ptr %slot)
  br label %merge1
merge1:
  %r1 = phi ptr [ %v, %entry ], [ %f1, %cold1 ]
  br i1 %br_cond, label %left, label %right
left:
  %lv = call i32 @read_left(ptr %ro)
  br label %join
right:
  %rv = call i32 @read_right(ptr %ro)
  br label %join
join:
  %sel = phi i32 [ %lv, %left ], [ %rv, %right ]
  %c2 = icmp ne i32 %sel, 0
  %e2 = and i1 %evac2, %c2
  br i1 %e2, label %cold2, label %merge2
cold2:
  %f2 = call ptr @scalanative_GC_helix_load_barrier(ptr %v, ptr %slot)
  br label %merge2
merge2:
  %r2 = phi ptr [ %v, %join ], [ %f2, %cold2 ]
  %out = call ptr @combine_ptrs(ptr %r1, ptr %r2)
  ret ptr %out
}

; 2. Negative: one arm of acyclic merge executes a memory-writing call.
define ptr @lb_dup_across_merge_one_arm_safepoint_neg(ptr %slot, ptr %v, ptr %ro, i1 %br_cond, i1 %evac1, i1 %evac2) {
entry:
  br i1 %evac1, label %cold1, label %merge1
cold1:
  %f1 = call ptr @scalanative_GC_helix_load_barrier(ptr %v, ptr %slot)
  br label %merge1
merge1:
  %r1 = phi ptr [ %v, %entry ], [ %f1, %cold1 ]
  br i1 %br_cond, label %left, label %right
left:
  call void @may_safepoint()
  ; An opaque value keeps this arm from being threaded past the merge.
  %lv = call i32 @read_left(ptr %ro)
  br label %join
right:
  %rv = call i32 @read_right(ptr %ro)
  br label %join
join:
  %sel = phi i32 [ %lv, %left ], [ %rv, %right ]
  %c2 = icmp ne i32 %sel, 0
  %e2 = and i1 %evac2, %c2
  br i1 %e2, label %cold2, label %merge2
cold2:
  %f2 = call ptr @scalanative_GC_helix_load_barrier(ptr %v, ptr %slot)
  br label %merge2
merge2:
  %r2 = phi ptr [ %v, %join ], [ %f2, %cold2 ]
  %out = call ptr @combine_ptrs(ptr %r1, ptr %r2)
  ret ptr %out
}

; 3. Negative: one arm of acyclic merge performs a heap store.
define ptr @lb_dup_across_merge_one_arm_store_neg(ptr %slot, ptr %v, ptr %other, ptr %ro, i1 %br_cond, i1 %evac1, i1 %evac2) {
entry:
  br i1 %evac1, label %cold1, label %merge1
cold1:
  %f1 = call ptr @scalanative_GC_helix_load_barrier(ptr %v, ptr %slot)
  br label %merge1
merge1:
  %r1 = phi ptr [ %v, %entry ], [ %f1, %cold1 ]
  br i1 %br_cond, label %left, label %right
left:
  store ptr null, ptr %other, align 8
  ; An opaque value keeps this arm from being threaded past the merge.
  %lv = call i32 @read_left(ptr %ro)
  br label %join
right:
  %rv = call i32 @read_right(ptr %ro)
  br label %join
join:
  %sel = phi i32 [ %lv, %left ], [ %rv, %right ]
  %c2 = icmp ne i32 %sel, 0
  %e2 = and i1 %evac2, %c2
  br i1 %e2, label %cold2, label %merge2
cold2:
  %f2 = call ptr @scalanative_GC_helix_load_barrier(ptr %v, ptr %slot)
  br label %merge2
merge2:
  %r2 = phi ptr [ %v, %join ], [ %f2, %cold2 ]
  %out = call ptr @combine_ptrs(ptr %r1, ptr %r2)
  ret ptr %out
}

; 4. Negative: loop header has unvisited backedge, LB before loop must not propagate across it.
define ptr @lb_dup_across_loop_header_neg(ptr %slot, ptr %v, i32 %n, i1 %evac1, i1 %evac2) {
entry:
  br i1 %evac1, label %cold1, label %merge1
cold1:
  %f1 = call ptr @scalanative_GC_helix_load_barrier(ptr %v, ptr %slot)
  br label %merge1
merge1:
  %r1 = phi ptr [ %v, %entry ], [ %f1, %cold1 ]
  br label %loop
loop:
  %i = phi i32 [ 0, %merge1 ], [ %ni, %loop_latch ]
  %acc = phi ptr [ %r1, %merge1 ], [ %r2, %loop_latch ]
  br i1 %evac2, label %cold2, label %merge2
cold2:
  %f2 = call ptr @scalanative_GC_helix_load_barrier(ptr %v, ptr %slot)
  br label %merge2
merge2:
  %r2 = phi ptr [ %v, %loop ], [ %f2, %cold2 ]
  call void @may_safepoint()
  br label %loop_latch
loop_latch:
  %ni = add i32 %i, 1
  %cont = icmp slt i32 %ni, %n
  br i1 %cont, label %loop, label %exit
exit:
  ret ptr %acc
}

; 5. Negative: 9 distinct predecessors exceed cap of 8 -> must not intersect.
define ptr @lb_dup_across_merge_gt8_preds_neg(ptr %slot, ptr %v, ptr %ro, i32 %sw, i1 %evac1, i1 %evac2) {
entry:
  br i1 %evac1, label %cold1, label %merge1
cold1:
  %f1 = call ptr @scalanative_GC_helix_load_barrier(ptr %v, ptr %slot)
  br label %merge1
merge1:
  %r1 = phi ptr [ %v, %entry ], [ %f1, %cold1 ]
  switch i32 %sw, label %a8 [
    i32 0, label %a0
    i32 1, label %a1
    i32 2, label %a2
    i32 3, label %a3
    i32 4, label %a4
    i32 5, label %a5
    i32 6, label %a6
    i32 7, label %a7
  ]
a0:
  %x0 = call i32 @read_a0(ptr %ro)
  br label %join
a1:
  %x1 = call i32 @read_a1(ptr %ro)
  br label %join
a2:
  %x2 = call i32 @read_a2(ptr %ro)
  br label %join
a3:
  %x3 = call i32 @read_a3(ptr %ro)
  br label %join
a4:
  %x4 = call i32 @read_a4(ptr %ro)
  br label %join
a5:
  %x5 = call i32 @read_a5(ptr %ro)
  br label %join
a6:
  %x6 = call i32 @read_a6(ptr %ro)
  br label %join
a7:
  %x7 = call i32 @read_a7(ptr %ro)
  br label %join
a8:
  %x8 = call i32 @read_a8(ptr %ro)
  br label %join
join:
  %sel = phi i32 [ %x0, %a0 ], [ %x1, %a1 ], [ %x2, %a2 ], [ %x3, %a3 ], [ %x4, %a4 ], [ %x5, %a5 ], [ %x6, %a6 ], [ %x7, %a7 ], [ %x8, %a8 ]
  %c2 = icmp ne i32 %sel, 0
  %e2 = and i1 %evac2, %c2
  br i1 %e2, label %cold2, label %merge2
cold2:
  %f2 = call ptr @scalanative_GC_helix_load_barrier(ptr %v, ptr %slot)
  br label %merge2
merge2:
  %r2 = phi ptr [ %v, %join ], [ %f2, %cold2 ]
  %out = call ptr @combine_ptrs(ptr %r1, ptr %r2)
  ret ptr %out
}

; 6. Positive: 2 distinct predecessors with duplicate switch edges to join.
define ptr @lb_dup_across_merge_dup_switch_edge_pos(ptr %slot, ptr %v, ptr %ro, i32 %sw, i1 %evac1, i1 %evac2) {
entry:
  br i1 %evac1, label %cold1, label %merge1
cold1:
  %f1 = call ptr @scalanative_GC_helix_load_barrier(ptr %v, ptr %slot)
  br label %merge1
merge1:
  %r1 = phi ptr [ %v, %entry ], [ %f1, %cold1 ]
  switch i32 %sw, label %right [
    i32 0, label %left
    i32 1, label %join
    i32 2, label %join
  ]
left:
  %lv = call i32 @read_left(ptr %ro)
  br label %join
right:
  %rv = call i32 @read_right(ptr %ro)
  br label %join
join:
  %sel = phi i32 [ 1, %merge1 ], [ 1, %merge1 ], [ %lv, %left ], [ %rv, %right ]
  %c2 = icmp ne i32 %sel, 0
  %e2 = and i1 %evac2, %c2
  br i1 %e2, label %cold2, label %merge2
cold2:
  %f2 = call ptr @scalanative_GC_helix_load_barrier(ptr %v, ptr %slot)
  br label %merge2
merge2:
  %r2 = phi ptr [ %v, %join ], [ %f2, %cold2 ]
  %out = call ptr @combine_ptrs(ptr %r1, ptr %r2)
  ret ptr %out
}

; 7. Positive: compressed-ref CrefPhis across an acyclic if/else merge.
define ptr @lb_cref_dup_across_acyclic_merge_pos(ptr %slot, ptr %ro, i1 %br_cond, i1 %evac1, i1 %evac2) {
entry:
  %base = load i64, ptr getelementptr inbounds (%HelixState, ptr @scalanative_GC_helix_state, i64 0, i32 6), align 8, !invariant.load !0
  %raw1 = load i32, ptr %slot, align 4
  %z1 = zext i32 %raw1 to i64
  %s1 = shl nuw nsw i64 %z1, 3
  %a1 = add i64 %s1, %base
  %n1 = icmp eq i32 %raw1, 0
  %p1 = inttoptr i64 %a1 to ptr
  %d1 = select i1 %n1, ptr null, ptr %p1
  br i1 %evac1, label %cold1, label %merge1
cold1:
  %f1 = call ptr @scalanative_GC_helix_load_barrier(ptr %d1, ptr nonnull %slot)
  br label %merge1
merge1:
  %r1 = phi ptr [ %d1, %entry ], [ %f1, %cold1 ]
  br i1 %br_cond, label %left, label %right
left:
  %lv = call i32 @read_left(ptr %ro)
  br label %join
right:
  %rv = call i32 @read_right(ptr %ro)
  br label %join
join:
  %sel = phi i32 [ %lv, %left ], [ %rv, %right ]
  %raw2 = load i32, ptr %slot, align 4
  %z2 = zext i32 %raw2 to i64
  %s2 = shl nuw nsw i64 %z2, 3
  %a2 = add i64 %s2, %base
  %n2 = icmp eq i32 %raw2, 0
  %p2 = inttoptr i64 %a2 to ptr
  %d2 = select i1 %n2, ptr null, ptr %p2
  %c2 = icmp ne i32 %sel, 0
  %e2 = and i1 %evac2, %c2
  br i1 %e2, label %cold2, label %merge2
cold2:
  %f2 = call ptr @scalanative_GC_helix_load_barrier(ptr %d2, ptr nonnull %slot)
  br label %merge2
merge2:
  %r2 = phi ptr [ %d2, %join ], [ %f2, %cold2 ]
  %out = call ptr @combine_ptrs(ptr %r1, ptr %r2)
  ret ptr %out
}

; 8. Positive: direct CallInst ForwardedVals intersection across acyclic merge.
define ptr @lb_forwarded_across_acyclic_merge_pos(ptr %slot1, ptr %slot2, ptr %v, ptr %ro, i1 %br_cond) {
entry:
  %f1 = call ptr @scalanative_GC_helix_load_barrier(ptr %v, ptr %slot1)
  br i1 %br_cond, label %left, label %right
left:
  %lv = call i32 @read_left(ptr %ro)
  br label %join
right:
  %rv = call i32 @read_right(ptr %ro)
  br label %join
join:
  %sel = phi i32 [ %lv, %left ], [ %rv, %right ]
  %f2 = call ptr @scalanative_GC_helix_load_barrier(ptr %f1, ptr %slot2)
  %c2 = icmp ne i32 %sel, 0
  %out = select i1 %c2, ptr %f1, ptr %f2
  ret ptr %out
}

!0 = !{}
RPO_IR

HELIX_OPTIMIZER_STATS=1 HELIX_OPTIMIZER_VERIFY=1 "$OPT" \
  -load-pass-plugin="$PLUGIN" \
  -passes='default<O2>' \
  -S "$TMP_DIR/rpo_merge.ll" -o "$TMP_DIR/rpo_out.ll" 2> "$TMP_DIR/rpo_stats.txt"

cat "$TMP_DIR/rpo_stats.txt"

count_rpo_calls() {
  fn="$1"
  awk "/^define .*@${fn}\(/,/^}/" "$TMP_DIR/rpo_out.ll" | grep -cE 'call .*@scalanative_GC_helix_load_barrier' || true
}

check_rpo_eq() {
  name="$1"
  got="$2"
  want="$3"
  if [ "$got" -ne "$want" ]; then
    echo "FAIL: $name (got $got barrier calls, want $want)" >&2
    awk "/^define .*@${name}\(/,/^}/" "$TMP_DIR/rpo_out.ll" >&2
    exit 1
  fi
  echo "PASS: $name ($got calls)"
}

check_rpo_has_merge() {
  name="$1"
  label="${2:-join}"
  if ! awk "/^define .*@${name}\(/,/^}/" "$TMP_DIR/rpo_out.ll" | grep -qE "^${label}:.*preds = %.*, %"; then
    echo "FAIL: $name (vacuous: ${label} merge block was collapsed by -O2)" >&2
    awk "/^define .*@${name}\(/,/^}/" "$TMP_DIR/rpo_out.ll" >&2
    exit 1
  fi
}

check_rpo_has_merge lb_dup_across_acyclic_merge_pos           merge2
check_rpo_has_merge lb_dup_across_merge_one_arm_safepoint_neg join
check_rpo_has_merge lb_dup_across_merge_one_arm_store_neg     join
check_rpo_has_merge lb_dup_across_loop_header_neg             loop
check_rpo_has_merge lb_dup_across_merge_gt8_preds_neg         join
check_rpo_has_merge lb_dup_across_merge_dup_switch_edge_pos   merge2
check_rpo_has_merge lb_cref_dup_across_acyclic_merge_pos      join
check_rpo_has_merge lb_forwarded_across_acyclic_merge_pos     join

check_rpo_eq lb_dup_across_acyclic_merge_pos           "$(count_rpo_calls lb_dup_across_acyclic_merge_pos)"           1
check_rpo_eq lb_dup_across_merge_one_arm_safepoint_neg "$(count_rpo_calls lb_dup_across_merge_one_arm_safepoint_neg)" 2
check_rpo_eq lb_dup_across_merge_one_arm_store_neg     "$(count_rpo_calls lb_dup_across_merge_one_arm_store_neg)"     2
check_rpo_eq lb_dup_across_loop_header_neg             "$(count_rpo_calls lb_dup_across_loop_header_neg)"             2
check_rpo_eq lb_dup_across_merge_gt8_preds_neg         "$(count_rpo_calls lb_dup_across_merge_gt8_preds_neg)"         2
check_rpo_eq lb_dup_across_merge_dup_switch_edge_pos   "$(count_rpo_calls lb_dup_across_merge_dup_switch_edge_pos)"   1
check_rpo_eq lb_cref_dup_across_acyclic_merge_pos      "$(count_rpo_calls lb_cref_dup_across_acyclic_merge_pos)"      1
check_rpo_eq lb_forwarded_across_acyclic_merge_pos     "$(count_rpo_calls lb_forwarded_across_acyclic_merge_pos)"     1

grep -q 'VERIFY FAIL' "$TMP_DIR/rpo_stats.txt" && { echo "FAIL: rpo_merge verifier error" >&2; exit 1; }
grep -q 'lb_elided_dup=4' "$TMP_DIR/rpo_stats.txt" || { echo "FAIL: expected lb_elided_dup=4 in rpo_merge.ll" >&2; exit 1; }
echo "ALL RPO MERGE TESTS PASS"

# Trailing GVN/PRE pure load + icmp inside load-barrier cold block.
cat > "$TMP_DIR/trailing_pre_load.ll" << 'PRE_IR'
target triple = "x86_64-unknown-linux-gnu"

%helix_state = type { i8, i8, i8, i8, i64, i64, i64, i64, ptr, ptr, ptr }
@scalanative_GC_helix_state = external global %helix_state, align 8

declare ptr @scalanative_GC_helix_load_barrier(ptr, ptr) local_unnamed_addr
; Positive 1: First LB cold block has a GVN/PRE-style trailing pure load of
; @scalanative_GC_helix_state + icmp feeding a MergeBB PHI. Second LB on the
; same (slot, val) must be elided (1 call left).
define i32 @lb_trailing_pre_load_dup_pure_pos(ptr %slot, ptr %out) gc "statepoint-example" {
entry:
  %v1 = load ptr, ptr %slot, align 8
  %f0 = load i8, ptr @scalanative_GC_helix_state, align 8
  %c0 = icmp eq i8 %f0, 0
  br i1 %c0, label %merge1, label %cold1

cold1:
  %lb1 = call ptr @scalanative_GC_helix_load_barrier(ptr %v1, ptr nonnull %slot)
  %pre = load i8, ptr @scalanative_GC_helix_state, align 8
  %c_pre = icmp eq i8 %pre, 0
  br label %merge1

merge1:
  %p1 = phi ptr [ %v1, %entry ], [ %lb1, %cold1 ]
  %c1 = phi i1 [ %c0, %entry ], [ %c_pre, %cold1 ]
  %x1 = load i32, ptr %p1, align 4
  %x2 = load i32, ptr %out, align 4
  %sum1 = add i32 %x1, %x2
  br i1 %c1, label %merge2, label %cold2

cold2:
  %lb2 = call ptr @scalanative_GC_helix_load_barrier(ptr %v1, ptr nonnull %slot)
  br label %merge2

merge2:
  %p2 = phi ptr [ %v1, %merge1 ], [ %lb2, %cold2 ]
  %x3 = load i32, ptr %p2, align 4
  %sum2 = add i32 %sum1, %x3
  ret i32 %sum2
}

; Negative 1: Trailing volatile load in ColdBB must block matching/elision even
; when MergePhi is only null-checked.
define i1 @lb_trailing_volatile_load_neg(ptr %slot, ptr %vslot) gc "statepoint-example" {
entry:
  %v = load ptr, ptr %slot, align 8
  %f0 = load i8, ptr @scalanative_GC_helix_state, align 8
  %c0 = icmp eq i8 %f0, 0
  br i1 %c0, label %merge, label %cold

cold:
  %lb = call ptr @scalanative_GC_helix_load_barrier(ptr %v, ptr nonnull %slot)
  %vl = load volatile i32, ptr %vslot, align 4
  br label %merge

merge:
  %p = phi ptr [ %v, %entry ], [ %lb, %cold ]
  %is_null = icmp eq ptr %p, null
  ret i1 %is_null
}

; Negative 2: Trailing atomic acquire load in ColdBB must block matching/elision.
define i1 @lb_trailing_atomic_load_neg(ptr %slot, ptr %aslot) gc "statepoint-example" {
entry:
  %v = load ptr, ptr %slot, align 8
  %f0 = load i8, ptr @scalanative_GC_helix_state, align 8
  %c0 = icmp eq i8 %f0, 0
  br i1 %c0, label %merge, label %cold

cold:
  %lb = call ptr @scalanative_GC_helix_load_barrier(ptr %v, ptr nonnull %slot)
  %al = load atomic i32, ptr %aslot acquire, align 4
  br label %merge

merge:
  %p = phi ptr [ %v, %entry ], [ %lb, %cold ]
  %is_null = icmp eq ptr %p, null
  ret i1 %is_null
}

; Negative 3 (P0 regression): Null-check-only %p with a trailing pure load/icmp
; feeding a divergent side-PHI (%flag = phi i1 [false, %entry], [%xc, %cold])
; must NOT be removed because removeLoadBarrierDiamond would drop %xc.
define i1 @lb_trailing_side_phi_divergent_neg(ptr %slot, ptr %xslot) gc "statepoint-example" {
entry:
  %v = load ptr, ptr %slot, align 8
  %f0 = load i8, ptr @scalanative_GC_helix_state, align 8
  %c0 = icmp eq i8 %f0, 0
  br i1 %c0, label %merge, label %cold

cold:
  %lb = call ptr @scalanative_GC_helix_load_barrier(ptr %v, ptr nonnull %slot)
  %xl = load i32, ptr %xslot, align 4
  %xc = icmp eq i32 %xl, 0
  br label %merge

merge:
  %p = phi ptr [ %v, %entry ], [ %lb, %cold ]
  %flag = phi i1 [ false, %entry ], [ %xc, %cold ]
  %is_null = icmp eq ptr %p, null
  %res = and i1 %is_null, %flag
  ret i1 %res
}

; Positive 2: Null-check-only %p with a trailing pure load/icmp used only
; inside ColdBB (no divergent side-PHI in MergeBB) is safely removed (0 calls).
define i1 @lb_trailing_pure_load_dead_nullcheck_pos(ptr %slot, ptr %xslot) gc "statepoint-example" {
entry:
  %v = load ptr, ptr %slot, align 8
  %f0 = load i8, ptr @scalanative_GC_helix_state, align 8
  %c0 = icmp eq i8 %f0, 0
  br i1 %c0, label %merge, label %cold

cold:
  %lb = call ptr @scalanative_GC_helix_load_barrier(ptr %v, ptr nonnull %slot)
  %xl = load i32, ptr %xslot, align 4
  %xc = icmp eq i32 %xl, 0
  br label %merge

merge:
  %p = phi ptr [ %v, %entry ], [ %lb, %cold ]
  %is_null = icmp eq ptr %p, null
  ret i1 %is_null
}

; Negative 4: Disallowed trailing op (select + store) in ColdBB with no
; divergent MergeBB side-PHI must not match (1 call).
define i1 @lb_trailing_disallowed_op_neg(ptr %slot, ptr %xslot, i1 %sel_cond) gc "statepoint-example" {
entry:
  %v = load ptr, ptr %slot, align 8
  %f0 = load i8, ptr @scalanative_GC_helix_state, align 8
  %c0 = icmp eq i8 %f0, 0
  br i1 %c0, label %merge, label %cold

cold:
  %lb = call ptr @scalanative_GC_helix_load_barrier(ptr %v, ptr nonnull %slot)
  %xl = load i32, ptr %xslot, align 4
  %xs = select i1 %sel_cond, i32 %xl, i32 7
  store i32 %xs, ptr %xslot, align 4
  br label %merge

merge:
  %p = phi ptr [ %v, %entry ], [ %lb, %cold ]
  %is_null = icmp eq ptr %p, null
  ret i1 %is_null
}
PRE_IR

HELIX_OPTIMIZER_STATS=1 HELIX_OPTIMIZER_VERIFY=1 "$OPT" \
  -load-pass-plugin="$PLUGIN" \
  -passes='default<O2>' \
  -S "$TMP_DIR/trailing_pre_load.ll" -o "$TMP_DIR/trailing_pre_out.ll" 2> "$TMP_DIR/trailing_pre_stats.txt"

cat "$TMP_DIR/trailing_pre_stats.txt"

count_pre_calls() {
  fn="$1"
  awk "/^define .*@${fn}\(/,/^}/" "$TMP_DIR/trailing_pre_out.ll" | grep -cE 'call .*@scalanative_GC_helix_load_barrier' || true
}

check_pre_eq() {
  name="$1"
  got="$2"
  want="$3"
  if [ "$got" -ne "$want" ]; then
    echo "FAIL: $name (got $got barrier calls, want $want)" >&2
    awk "/^define .*@${name}\(/,/^}/" "$TMP_DIR/trailing_pre_out.ll" >&2
    exit 1
  fi
  echo "PASS: $name ($got calls)"
}

check_pre_eq lb_trailing_pre_load_dup_pure_pos        "$(count_pre_calls lb_trailing_pre_load_dup_pure_pos)"        1
check_pre_eq lb_trailing_volatile_load_neg          "$(count_pre_calls lb_trailing_volatile_load_neg)"          1
check_pre_eq lb_trailing_atomic_load_neg            "$(count_pre_calls lb_trailing_atomic_load_neg)"            1
check_pre_eq lb_trailing_side_phi_divergent_neg     "$(count_pre_calls lb_trailing_side_phi_divergent_neg)"     1
check_pre_eq lb_trailing_pure_load_dead_nullcheck_pos "$(count_pre_calls lb_trailing_pure_load_dead_nullcheck_pos)" 0
check_pre_eq lb_trailing_disallowed_op_neg          "$(count_pre_calls lb_trailing_disallowed_op_neg)"          1

grep -q 'VERIFY FAIL' "$TMP_DIR/trailing_pre_stats.txt" && { echo "FAIL: trailing_pre_load verifier error" >&2; exit 1; }
grep -q 'lb_elided_dup=1' "$TMP_DIR/trailing_pre_stats.txt" || { echo "FAIL: expected lb_elided_dup=1 in trailing_pre_load.ll" >&2; exit 1; }
grep -q 'lb_elided_nullcheck=1' "$TMP_DIR/trailing_pre_stats.txt" || { echo "FAIL: expected lb_elided_nullcheck=1 in trailing_pre_load.ll" >&2; exit 1; }
echo "ALL TRAILING PRE LOAD TESTS PASS"

# ---------------------------------------------------------------------------
# Same-slot pure reload side-PHI equivalence tests (canRemoveLoadBarrierDiamond)
# ---------------------------------------------------------------------------
cat > "$TMP_DIR/same_slot_side_phi.ll" << 'IR'
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

%HelixState = type { i8, i8, i8, i8, i64, i64, i64, i64, ptr, ptr, ptr }
@scalanative_GC_helix_state = external global %HelixState

declare ptr @scalanative_GC_helix_load_barrier(ptr, ptr)
declare void @use_ptr(ptr)
declare void @may_mutate(ptr)

; Positive: duplicate diamond whose side-PHI reloads the exact same non-state
; pointer/type in ColdBB as a pure load in PredBB with only a noop pin asm
; between PredVal and PredBr -> second barrier elided (1 call, lb_elided_dup=1).
define i32 @lb_sidephi_same_slot_reload_pos(ptr %slot, ptr %xslot, i1 %c1, i1 %c2) gc "statepoint-example" {
entry:
  %v1 = load ptr, ptr %slot, align 8
  br i1 %c1, label %merge1, label %cold1

cold1:
  %lb1 = call ptr @scalanative_GC_helix_load_barrier(ptr %v1, ptr nonnull %slot)
  br label %merge1

merge1:
  %p1 = phi ptr [ %v1, %entry ], [ %lb1, %cold1 ]
  %x0 = load i32, ptr %xslot, align 4
  %pin = call ptr asm sideeffect "", "=r,0"(ptr %v1) #0
  br i1 %c2, label %merge2, label %cold2

cold2:
  %lb2 = call ptr @scalanative_GC_helix_load_barrier(ptr %pin, ptr nonnull %slot)
  %x_pre = load i32, ptr %xslot, align 4
  br label %merge2

merge2:
  %p2 = phi ptr [ %pin, %merge1 ], [ %lb2, %cold2 ]
  %x = phi i32 [ %x0, %merge1 ], [ %x_pre, %cold2 ]
  call void @use_ptr(ptr %p1)
  call void @use_ptr(ptr %p2)
  ret i32 %x
}

; Negative 1: same-slot reload of @scalanative_GC_helix_state must NOT be elided.
define i8 @lb_sidephi_state_gv_neg(ptr %slot, i1 %c1) gc "statepoint-example" {
entry:
  %v1 = load ptr, ptr %slot, align 8
  br i1 %c1, label %merge1, label %cold1

cold1:
  %lb1 = call ptr @scalanative_GC_helix_load_barrier(ptr %v1, ptr nonnull %slot)
  br label %merge1

merge1:
  %p1 = phi ptr [ %v1, %entry ], [ %lb1, %cold1 ]
  %s0 = load i8, ptr @scalanative_GC_helix_state, align 8
  %sc = icmp eq i8 %s0, 0
  %pin = call ptr asm sideeffect "", "=r,0"(ptr %v1) #0
  br i1 %sc, label %merge2, label %cold2

cold2:
  %lb2 = call ptr @scalanative_GC_helix_load_barrier(ptr %pin, ptr nonnull %slot)
  %s_pre = load i8, ptr @scalanative_GC_helix_state, align 8
  br label %merge2

merge2:
  %p2 = phi ptr [ %pin, %merge1 ], [ %lb2, %cold2 ]
  %s = phi i8 [ %s0, %merge1 ], [ %s_pre, %cold2 ]
  call void @use_ptr(ptr %p1)
  call void @use_ptr(ptr %p2)
  ret i8 %s
}

; Negative 2: intervening store in PredBB between PredVal and PredBr must NOT be elided.
define i32 @lb_sidephi_intervening_store_neg(ptr %slot, ptr %xslot, ptr %out, i1 %c1, i1 %c2) gc "statepoint-example" {
entry:
  %v1 = load ptr, ptr %slot, align 8
  br i1 %c1, label %merge1, label %cold1

cold1:
  %lb1 = call ptr @scalanative_GC_helix_load_barrier(ptr %v1, ptr nonnull %slot)
  br label %merge1

merge1:
  %p1 = phi ptr [ %v1, %entry ], [ %lb1, %cold1 ]
  %x0 = load i32, ptr %xslot, align 4
  store i32 42, ptr %out, align 4
  %pin = call ptr asm sideeffect "", "=r,0"(ptr %v1) #0
  br i1 %c2, label %merge2, label %cold2

cold2:
  %lb2 = call ptr @scalanative_GC_helix_load_barrier(ptr %pin, ptr nonnull %slot)
  %x_pre = load i32, ptr %xslot, align 4
  br label %merge2

merge2:
  %p2 = phi ptr [ %pin, %merge1 ], [ %lb2, %cold2 ]
  %x = phi i32 [ %x0, %merge1 ], [ %x_pre, %cold2 ]
  call void @use_ptr(ptr %p1)
  call void @use_ptr(ptr %p2)
  ret i32 %x
}

; Negative 3: intervening call in PredBB between PredVal and PredBr must NOT be elided.
define i32 @lb_sidephi_intervening_call_neg(ptr %slot, ptr %xslot, i1 %c1, i1 %c2) gc "statepoint-example" {
entry:
  %v1 = load ptr, ptr %slot, align 8
  br i1 %c1, label %merge1, label %cold1

cold1:
  %lb1 = call ptr @scalanative_GC_helix_load_barrier(ptr %v1, ptr nonnull %slot)
  br label %merge1

merge1:
  %p1 = phi ptr [ %v1, %entry ], [ %lb1, %cold1 ]
  %x0 = load i32, ptr %xslot, align 4
  call void @may_mutate(ptr %xslot)
  %pin = call ptr asm sideeffect "", "=r,0"(ptr %v1) #0
  br i1 %c2, label %merge2, label %cold2

cold2:
  %lb2 = call ptr @scalanative_GC_helix_load_barrier(ptr %pin, ptr nonnull %slot)
  %x_pre = load i32, ptr %xslot, align 4
  br label %merge2

merge2:
  %p2 = phi ptr [ %pin, %merge1 ], [ %lb2, %cold2 ]
  %x = phi i32 [ %x0, %merge1 ], [ %x_pre, %cold2 ]
  call void @use_ptr(ptr %p1)
  call void @use_ptr(ptr %p2)
  ret i32 %x
}

; Negative 4: intervening atomic acquire load between PredVal and PredBr must NOT be elided.
define i32 @lb_sidephi_intervening_acquire_load_neg(ptr %slot, ptr %xslot, ptr %flag, i1 %c1, i1 %c2) gc "statepoint-example" {
entry:
  %v1 = load ptr, ptr %slot, align 8
  br i1 %c1, label %merge1, label %cold1

cold1:
  %lb1 = call ptr @scalanative_GC_helix_load_barrier(ptr %v1, ptr nonnull %slot)
  br label %merge1

merge1:
  %p1 = phi ptr [ %v1, %entry ], [ %lb1, %cold1 ]
  %x0 = load i32, ptr %xslot, align 4
  %acq = load atomic i32, ptr %flag acquire, align 4
  %acqc = icmp eq i32 %acq, 0
  %pin = call ptr asm sideeffect "", "=r,0"(ptr %v1) #0
  br i1 %acqc, label %merge2, label %cold2

cold2:
  %lb2 = call ptr @scalanative_GC_helix_load_barrier(ptr %pin, ptr nonnull %slot)
  %x_pre = load i32, ptr %xslot, align 4
  br label %merge2

merge2:
  %p2 = phi ptr [ %pin, %merge1 ], [ %lb2, %cold2 ]
  %x = phi i32 [ %x0, %merge1 ], [ %x_pre, %cold2 ]
  call void @use_ptr(ptr %p1)
  call void @use_ptr(ptr %p2)
  ret i32 %x
}

; Negative 5: reload of a different pointer must NOT be elided.
define i32 @lb_sidephi_diff_ptr_neg(ptr %slot, ptr %xslot, ptr %yslot, i1 %c1, i1 %c2) gc "statepoint-example" {
entry:
  %v1 = load ptr, ptr %slot, align 8
  br i1 %c1, label %merge1, label %cold1

cold1:
  %lb1 = call ptr @scalanative_GC_helix_load_barrier(ptr %v1, ptr nonnull %slot)
  br label %merge1

merge1:
  %p1 = phi ptr [ %v1, %entry ], [ %lb1, %cold1 ]
  %x0 = load i32, ptr %xslot, align 4
  %pin = call ptr asm sideeffect "", "=r,0"(ptr %v1) #0
  br i1 %c2, label %merge2, label %cold2

cold2:
  %lb2 = call ptr @scalanative_GC_helix_load_barrier(ptr %pin, ptr nonnull %slot)
  %y_pre = load i32, ptr %yslot, align 4
  br label %merge2

merge2:
  %p2 = phi ptr [ %pin, %merge1 ], [ %lb2, %cold2 ]
  %x = phi i32 [ %x0, %merge1 ], [ %y_pre, %cold2 ]
  call void @use_ptr(ptr %p1)
  call void @use_ptr(ptr %p2)
  ret i32 %x
}

; Negative 6: same base object as M.Slot with overlapping byte offset must NOT be elided.
define i32 @lb_sidephi_same_base_overlap_neg(ptr %base, i1 %c1, i1 %c2) gc "statepoint-example" {
entry:
  %slot = getelementptr inbounds i8, ptr %base, i64 8
  %slot_pin = call ptr asm sideeffect "", "=r,0"(ptr %slot) #0
  %overlap = getelementptr inbounds i8, ptr %base, i64 12
  %v1 = load ptr, ptr %slot, align 8
  br i1 %c1, label %merge1, label %cold1

cold1:
  %lb1 = call ptr @scalanative_GC_helix_load_barrier(ptr %v1, ptr nonnull %slot)
  br label %merge1

merge1:
  %p1 = phi ptr [ %v1, %entry ], [ %lb1, %cold1 ]
  %x0 = load i32, ptr %overlap, align 4
  %pin = call ptr asm sideeffect "", "=r,0"(ptr %v1) #0
  br i1 %c2, label %merge2, label %cold2

cold2:
  %lb2 = call ptr @scalanative_GC_helix_load_barrier(ptr %pin, ptr nonnull %slot_pin)
  %x_pre = load i32, ptr %overlap, align 4
  br label %merge2

merge2:
  %p2 = phi ptr [ %pin, %merge1 ], [ %lb2, %cold2 ]
  %x = phi i32 [ %x0, %merge1 ], [ %x_pre, %cold2 ]
  call void @use_ptr(ptr %p1)
  call void @use_ptr(ptr %p2)
  ret i32 %x
}

attributes #0 = { nofree nounwind willreturn memory(inaccessiblemem: readwrite) "gc-leaf-function" }
IR

HELIX_OPTIMIZER_STATS=1 HELIX_OPTIMIZER_VERIFY=1 "$OPT" \
  -load-pass-plugin="$PLUGIN" \
  -passes='default<O2>' \
  -S "$TMP_DIR/same_slot_side_phi.ll" -o "$TMP_DIR/same_slot_side_phi_out.ll" 2> "$TMP_DIR/same_slot_side_phi_stats.txt"

cat "$TMP_DIR/same_slot_side_phi_stats.txt"

count_sp_calls() {
  fn="$1"
  awk "/^define .*@${fn}\(/,/^}/" "$TMP_DIR/same_slot_side_phi_out.ll" | grep -cE 'call .*@scalanative_GC_helix_load_barrier' || true
}

check_sp_eq() {
  name="$1"
  got="$2"
  want="$3"
  if [ "$got" -ne "$want" ]; then
    echo "FAIL: $name (got $got barrier calls, want $want)" >&2
    awk "/^define .*@${name}\(/,/^}/" "$TMP_DIR/same_slot_side_phi_out.ll" >&2
    exit 1
  fi
  echo "PASS: $name ($got calls)"
}

check_sp_eq lb_sidephi_same_slot_reload_pos           "$(count_sp_calls lb_sidephi_same_slot_reload_pos)"           1
check_sp_eq lb_sidephi_state_gv_neg                    "$(count_sp_calls lb_sidephi_state_gv_neg)"                    2
check_sp_eq lb_sidephi_intervening_store_neg           "$(count_sp_calls lb_sidephi_intervening_store_neg)"           2
check_sp_eq lb_sidephi_intervening_call_neg            "$(count_sp_calls lb_sidephi_intervening_call_neg)"            2
check_sp_eq lb_sidephi_intervening_acquire_load_neg    "$(count_sp_calls lb_sidephi_intervening_acquire_load_neg)"    2
check_sp_eq lb_sidephi_diff_ptr_neg                    "$(count_sp_calls lb_sidephi_diff_ptr_neg)"                    2
check_sp_eq lb_sidephi_same_base_overlap_neg           "$(count_sp_calls lb_sidephi_same_base_overlap_neg)"           2

grep -q 'VERIFY FAIL' "$TMP_DIR/same_slot_side_phi_stats.txt" && { echo "FAIL: same_slot_side_phi verifier error" >&2; exit 1; }
grep -q 'lb_elided_dup=1' "$TMP_DIR/same_slot_side_phi_stats.txt" || { echo "FAIL: expected lb_elided_dup=1 in same_slot_side_phi.ll" >&2; exit 1; }
echo "ALL SAME-SLOT SIDE-PHI TESTS PASS"

# ---------------------------------------------------------------------------
# Same-base-object non-overlapping field store disjointness tests
# ---------------------------------------------------------------------------
cat > "$TMP_DIR/same_base_store.ll" << 'IR'
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

%HelixState = type { i8, i8, i8, i8, i64, i64, i64, i64, ptr, ptr, ptr }
@scalanative_GC_helix_state = external global %HelixState

declare ptr @scalanative_GC_helix_load_barrier(ptr, ptr)
declare void @use_ptr(ptr)

; Positive 1: duplicate LB on obj+8 across non-overlapping store to obj+16 -> 1 call.
define void @lb_dup_across_same_base_disjoint_store_pos(ptr %obj, i1 %c1, i1 %c2) gc "statepoint-example" {
entry:
  %slot = getelementptr inbounds i8, ptr %obj, i64 8
  %other = getelementptr inbounds i8, ptr %obj, i64 16
  %v1 = load ptr, ptr %slot, align 8
  br i1 %c1, label %merge1, label %cold1

cold1:
  %lb1 = call ptr @scalanative_GC_helix_load_barrier(ptr %v1, ptr nonnull %slot)
  br label %merge1

merge1:
  %p1 = phi ptr [ %v1, %entry ], [ %lb1, %cold1 ]
  store i32 42, ptr %other, align 4
  %pin = call ptr asm sideeffect "", "=r,0"(ptr %v1) #0
  br i1 %c2, label %merge2, label %cold2

cold2:
  %lb2 = call ptr @scalanative_GC_helix_load_barrier(ptr %pin, ptr nonnull %slot)
  br label %merge2

merge2:
  %p2 = phi ptr [ %pin, %merge1 ], [ %lb2, %cold2 ]
  call void @use_ptr(ptr %p1)
  call void @use_ptr(ptr %p2)
  ret void
}

; Positive 2: compressed-ref duplicate LB on obj+8 across adjacent 4-byte store to obj+12 -> 1 call.
define void @lb_dup_across_same_base_cref_4byte_store_pos(ptr %obj, i1 %c1, i1 %c2, i1 %c3) gc "statepoint-example" {
entry:
  %slot = getelementptr inbounds i8, ptr %obj, i64 8
  %adj = getelementptr inbounds i8, ptr %obj, i64 12
  %base = load i64, ptr getelementptr inbounds (%HelixState, ptr @scalanative_GC_helix_state, i64 0, i32 6), align 8, !invariant.load !0
  %w1 = load i32, ptr %slot, align 4
  %z1 = zext i32 %w1 to i64
  %sh1 = shl nuw nsw i64 %z1, 3
  %a1 = add i64 %sh1, %base
  %n1 = icmp eq i32 %w1, 0
  %ip1 = inttoptr i64 %a1 to ptr
  %v1 = select i1 %n1, ptr null, ptr %ip1
  br i1 %c1, label %merge1, label %cold1

cold1:
  %lb1 = call ptr @scalanative_GC_helix_load_barrier(ptr %v1, ptr nonnull %slot)
  br label %merge1

merge1:
  %p1 = phi ptr [ %v1, %entry ], [ %lb1, %cold1 ]
  store i32 7, ptr %adj, align 4
  br i1 %c3, label %load2, label %done

load2:
  %w2 = load i32, ptr %slot, align 4
  %z2 = zext i32 %w2 to i64
  %sh2 = shl nuw nsw i64 %z2, 3
  %a2 = add i64 %sh2, %base
  %n2 = icmp eq i32 %w2, 0
  %ip2 = inttoptr i64 %a2 to ptr
  %v2 = select i1 %n2, ptr null, ptr %ip2
  %pin = call ptr asm sideeffect "", "=r,0"(ptr %v2) #0
  br i1 %c2, label %merge2, label %cold2

cold2:
  %lb2 = call ptr @scalanative_GC_helix_load_barrier(ptr %pin, ptr nonnull %slot)
  br label %merge2

merge2:
  %p2 = phi ptr [ %pin, %load2 ], [ %lb2, %cold2 ]
  call void @use_ptr(ptr %p2)
  br label %done

done:
  call void @use_ptr(ptr %p1)
  ret void
}

; Negative 1: overlapping store to obj+12 for generic 8-byte slot at obj+8 -> 2 calls.
define void @lb_dup_across_same_base_overlap_store_neg(ptr %obj, i1 %c1, i1 %c2) gc "statepoint-example" {
entry:
  %slot = getelementptr inbounds i8, ptr %obj, i64 8
  %ovl = getelementptr inbounds i8, ptr %obj, i64 12
  %v1 = load ptr, ptr %slot, align 8
  br i1 %c1, label %merge1, label %cold1

cold1:
  %lb1 = call ptr @scalanative_GC_helix_load_barrier(ptr %v1, ptr nonnull %slot)
  br label %merge1

merge1:
  %p1 = phi ptr [ %v1, %entry ], [ %lb1, %cold1 ]
  store i32 42, ptr %ovl, align 4
  %pin = call ptr asm sideeffect "", "=r,0"(ptr %v1) #0
  br i1 %c2, label %merge2, label %cold2

cold2:
  %lb2 = call ptr @scalanative_GC_helix_load_barrier(ptr %pin, ptr nonnull %slot)
  br label %merge2

merge2:
  %p2 = phi ptr [ %pin, %merge1 ], [ %lb2, %cold2 ]
  call void @use_ptr(ptr %p1)
  call void @use_ptr(ptr %p2)
  ret void
}

; Negative 2: atomic release store to disjoint obj+16 must still clear cache -> 2 calls.
define void @lb_dup_across_same_base_atomic_store_neg(ptr %obj, i1 %c1, i1 %c2) gc "statepoint-example" {
entry:
  %slot = getelementptr inbounds i8, ptr %obj, i64 8
  %other = getelementptr inbounds i8, ptr %obj, i64 16
  %v1 = load ptr, ptr %slot, align 8
  br i1 %c1, label %merge1, label %cold1

cold1:
  %lb1 = call ptr @scalanative_GC_helix_load_barrier(ptr %v1, ptr nonnull %slot)
  br label %merge1

merge1:
  %p1 = phi ptr [ %v1, %entry ], [ %lb1, %cold1 ]
  store atomic i32 42, ptr %other release, align 4
  %pin = call ptr asm sideeffect "", "=r,0"(ptr %v1) #0
  br i1 %c2, label %merge2, label %cold2

cold2:
  %lb2 = call ptr @scalanative_GC_helix_load_barrier(ptr %pin, ptr nonnull %slot)
  br label %merge2

merge2:
  %p2 = phi ptr [ %pin, %merge1 ], [ %lb2, %cold2 ]
  call void @use_ptr(ptr %p1)
  call void @use_ptr(ptr %p2)
  ret void
}

; Negative 3: store to a different unknown pointer base may alias -> 2 calls.
define void @lb_dup_across_unknown_base_store_neg(ptr %obj, ptr %other, i1 %c1, i1 %c2) gc "statepoint-example" {
entry:
  %slot = getelementptr inbounds i8, ptr %obj, i64 8
  %v1 = load ptr, ptr %slot, align 8
  br i1 %c1, label %merge1, label %cold1

cold1:
  %lb1 = call ptr @scalanative_GC_helix_load_barrier(ptr %v1, ptr nonnull %slot)
  br label %merge1

merge1:
  %p1 = phi ptr [ %v1, %entry ], [ %lb1, %cold1 ]
  store i32 42, ptr %other, align 4
  %pin = call ptr asm sideeffect "", "=r,0"(ptr %v1) #0
  br i1 %c2, label %merge2, label %cold2

cold2:
  %lb2 = call ptr @scalanative_GC_helix_load_barrier(ptr %pin, ptr nonnull %slot)
  br label %merge2

merge2:
  %p2 = phi ptr [ %pin, %merge1 ], [ %lb2, %cold2 ]
  call void @use_ptr(ptr %p1)
  call void @use_ptr(ptr %p2)
  ret void
}

; Negative 4: volatile store to disjoint obj+16 must still clear cache -> 2 calls.
define void @lb_dup_across_same_base_volatile_store_neg(ptr %obj, i1 %c1, i1 %c2) gc "statepoint-example" {
entry:
  %slot = getelementptr inbounds i8, ptr %obj, i64 8
  %other = getelementptr inbounds i8, ptr %obj, i64 16
  %v1 = load ptr, ptr %slot, align 8
  br i1 %c1, label %merge1, label %cold1

cold1:
  %lb1 = call ptr @scalanative_GC_helix_load_barrier(ptr %v1, ptr nonnull %slot)
  br label %merge1

merge1:
  %p1 = phi ptr [ %v1, %entry ], [ %lb1, %cold1 ]
  store volatile i32 42, ptr %other, align 4
  %pin = call ptr asm sideeffect "", "=r,0"(ptr %v1) #0
  br i1 %c2, label %merge2, label %cold2

cold2:
  %lb2 = call ptr @scalanative_GC_helix_load_barrier(ptr %pin, ptr nonnull %slot)
  br label %merge2

merge2:
  %p2 = phi ptr [ %pin, %merge1 ], [ %lb2, %cold2 ]
  call void @use_ptr(ptr %p1)
  call void @use_ptr(ptr %p2)
  ret void
}

; Negative 5: dynamic offset store on same base may alias -> 2 calls.
define void @lb_dup_across_same_base_dyn_offset_neg(ptr %obj, i64 %idx, i1 %c1, i1 %c2) gc "statepoint-example" {
entry:
  %slot = getelementptr inbounds i8, ptr %obj, i64 8
  %dyn = getelementptr i8, ptr %obj, i64 %idx
  %v1 = load ptr, ptr %slot, align 8
  br i1 %c1, label %merge1, label %cold1

cold1:
  %lb1 = call ptr @scalanative_GC_helix_load_barrier(ptr %v1, ptr nonnull %slot)
  br label %merge1

merge1:
  %p1 = phi ptr [ %v1, %entry ], [ %lb1, %cold1 ]
  store i32 42, ptr %dyn, align 4
  %pin = call ptr asm sideeffect "", "=r,0"(ptr %v1) #0
  br i1 %c2, label %merge2, label %cold2

cold2:
  %lb2 = call ptr @scalanative_GC_helix_load_barrier(ptr %pin, ptr nonnull %slot)
  br label %merge2

merge2:
  %p2 = phi ptr [ %pin, %merge1 ], [ %lb2, %cold2 ]
  call void @use_ptr(ptr %p1)
  call void @use_ptr(ptr %p2)
  ret void
}

attributes #0 = { nofree nounwind willreturn memory(inaccessiblemem: readwrite) "gc-leaf-function" }
!0 = !{}
IR

HELIX_OPTIMIZER_STATS=1 HELIX_OPTIMIZER_VERIFY=1 "$OPT" \
  -load-pass-plugin="$PLUGIN" \
  -passes='default<O2>' \
  -S "$TMP_DIR/same_base_store.ll" -o "$TMP_DIR/same_base_store_out.ll" 2> "$TMP_DIR/same_base_store_stats.txt"

cat "$TMP_DIR/same_base_store_stats.txt"

count_sb_calls() {
  fn="$1"
  awk "/^define .*@${fn}\(/,/^}/" "$TMP_DIR/same_base_store_out.ll" | grep -cE 'call .*@scalanative_GC_helix_load_barrier' || true
}

check_sb_eq() {
  name="$1"
  got="$2"
  want="$3"
  if [ "$got" -ne "$want" ]; then
    echo "FAIL: $name (got $got barrier calls, want $want)" >&2
    awk "/^define .*@${name}\(/,/^}/" "$TMP_DIR/same_base_store_out.ll" >&2
    exit 1
  fi
  echo "PASS: $name ($got calls)"
}

check_sb_eq lb_dup_across_same_base_disjoint_store_pos     "$(count_sb_calls lb_dup_across_same_base_disjoint_store_pos)"     1
check_sb_eq lb_dup_across_same_base_cref_4byte_store_pos   "$(count_sb_calls lb_dup_across_same_base_cref_4byte_store_pos)"   1
check_sb_eq lb_dup_across_same_base_overlap_store_neg      "$(count_sb_calls lb_dup_across_same_base_overlap_store_neg)"      2
check_sb_eq lb_dup_across_same_base_atomic_store_neg       "$(count_sb_calls lb_dup_across_same_base_atomic_store_neg)"       2
check_sb_eq lb_dup_across_unknown_base_store_neg           "$(count_sb_calls lb_dup_across_unknown_base_store_neg)"           2
check_sb_eq lb_dup_across_same_base_volatile_store_neg     "$(count_sb_calls lb_dup_across_same_base_volatile_store_neg)"     2
check_sb_eq lb_dup_across_same_base_dyn_offset_neg         "$(count_sb_calls lb_dup_across_same_base_dyn_offset_neg)"         2

grep -q 'VERIFY FAIL' "$TMP_DIR/same_base_store_stats.txt" && { echo "FAIL: same_base_store verifier error" >&2; exit 1; }
grep -q 'lb_elided_dup=2' "$TMP_DIR/same_base_store_stats.txt" || { echo "FAIL: expected lb_elided_dup=2 in same_base_store.ll" >&2; exit 1; }
echo "ALL SAME-BASE STORE DISJOINTNESS TESTS PASS"

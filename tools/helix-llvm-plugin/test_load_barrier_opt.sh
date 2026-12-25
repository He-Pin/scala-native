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
  for c in llvm-config-20 llvm-config-19 llvm-config-18 llvm-config-17 llvm-config-16 \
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
grep -q 'lb_elided_dup=6' "$TMP_DIR/stats.txt" || { echo "FAIL: expected lb_elided_dup=6" >&2; exit 1; }

echo "ALL PASS"

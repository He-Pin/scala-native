#!/bin/sh
# SPDX-License-Identifier: Apache-2.0
#
# Copyright 2026 Scala Native Contributors
#
# Regression tests for HelixOptimizer `@scalanative_GC_helix_state` CSE,
# acyclic multi-predecessor merge intersection, and synchronization-boundary
# invalidation.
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

cat > "$TMP_DIR/state_cse.ll" << 'IR'
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

%HelixState = type { i8, i8, i8, i8, i64, i64, i64, i64, ptr, ptr, ptr }
@scalanative_GC_helix_state = external global %HelixState

declare ptr @scalanative_GC_helix_load_barrier(ptr, ptr)
declare void @scalanative_GC_helix_satb_barrier(ptr)
declare void @scalanative_GC_helix_card_fast(ptr)
declare void @may_gc()
declare void @unknown_write(ptr)
declare i32 @__gxx_personality_v0(...)

; 1. Positive: back-to-back monotonic loads of evacActive in the same BB
define i8 @cse_same_bb_pos() {
entry:
  %e1 = load atomic i8, ptr @scalanative_GC_helix_state monotonic, align 1
  %e2 = load atomic i8, ptr @scalanative_GC_helix_state monotonic, align 1
  %e3 = load atomic i8, ptr @scalanative_GC_helix_state monotonic, align 1
  %s1 = add i8 %e1, %e2
  %s2 = add i8 %s1, %e3
  ret i8 %s2
}

; 2. Positive: mutable state load CSE across a 2-pred card_fast diamond merge
define i8 @cse_across_card_fast_diamond_pos(ptr %slot) {
entry:
  %e1 = load atomic i8, ptr @scalanative_GC_helix_state monotonic, align 1
  %c = icmp ne i8 %e1, 0
  br i1 %c, label %cold, label %merge
cold:
  call void @scalanative_GC_helix_card_fast(ptr %slot)
  br label %merge
merge:
  %e2 = load atomic i8, ptr @scalanative_GC_helix_state monotonic, align 1
  %r = add i8 %e1, %e2
  ret i8 %r
}

; 3. Positive: mutable state load CSE across non-aliasing card-table store
define i8 @cse_across_card_store_pos(i64 %idx) {
entry:
  %e1 = load atomic i8, ptr @scalanative_GC_helix_state monotonic, align 1
  %bias_ptr = getelementptr inbounds %HelixState, ptr @scalanative_GC_helix_state, i32 0, i32 10
  %bias = load ptr, ptr %bias_ptr, align 8
  %cptr = getelementptr inbounds i8, ptr %bias, i64 %idx
  store i8 1, ptr %cptr, align 1
  %e2 = load atomic i8, ptr @scalanative_GC_helix_state monotonic, align 1
  %r = add i8 %e1, %e2
  ret i8 %r
}

; 4. Negative: load_barrier performs real sync and MUST invalidate MutCache
define i8 @cse_across_lb_diamond_neg(ptr %v, ptr %slot) {
entry:
  %e1 = load atomic i8, ptr @scalanative_GC_helix_state monotonic, align 1
  %c = icmp ne i8 %e1, 0
  br i1 %c, label %cold, label %merge
cold:
  %fwd = call ptr @scalanative_GC_helix_load_barrier(ptr %v, ptr %slot)
  br label %merge
merge:
  %p = phi ptr [ %v, %entry ], [ %fwd, %cold ]
  %use = ptrtoint ptr %p to i64
  %e2 = load atomic i8, ptr @scalanative_GC_helix_state monotonic, align 1
  %trunc = trunc i64 %use to i8
  %res = add i8 %e2, %trunc
  ret i8 %res
}

; 5. Negative: satb_barrier performs real sync and MUST invalidate MutCache
define i8 @cse_across_satb_diamond_neg(ptr %slot) {
entry:
  %m_ptr = getelementptr inbounds %HelixState, ptr @scalanative_GC_helix_state, i32 0, i32 1
  %m1 = load atomic i8, ptr %m_ptr monotonic, align 1
  %c = icmp ne i8 %m1, 0
  br i1 %c, label %cold, label %merge
cold:
  call void @scalanative_GC_helix_satb_barrier(ptr %slot)
  br label %merge
merge:
  %m2 = load atomic i8, ptr %m_ptr monotonic, align 1
  ret i8 %m2
}

; 6. Negative: intervening safepoint call MUST NOT fold
define i8 @cse_safepoint_neg() {
entry:
  %e1 = load atomic i8, ptr @scalanative_GC_helix_state monotonic, align 1
  call void @may_gc()
  %e2 = load atomic i8, ptr @scalanative_GC_helix_state monotonic, align 1
  %r = add i8 %e1, %e2
  ret i8 %r
}

; 7. Negative: intervening invoke MUST NOT fold
define i8 @cse_invoke_neg() personality ptr @__gxx_personality_v0 {
entry:
  %e1 = load atomic i8, ptr @scalanative_GC_helix_state monotonic, align 1
  invoke void @may_gc() to label %cont unwind label %lpad
cont:
  %e2 = load atomic i8, ptr @scalanative_GC_helix_state monotonic, align 1
  %r = add i8 %e1, %e2
  ret i8 %r
lpad:
  %lp = landingpad { ptr, i32 } cleanup
  ret i8 %e1
}

; 8. Negative: intervening store to @scalanative_GC_helix_state MUST NOT fold
define i8 @cse_state_store_neg(i8 %val) {
entry:
  %e1 = load atomic i8, ptr @scalanative_GC_helix_state monotonic, align 1
  store i8 %val, ptr @scalanative_GC_helix_state, align 1
  %e2 = load atomic i8, ptr @scalanative_GC_helix_state monotonic, align 1
  %r = add i8 %e1, %e2
  ret i8 %r
}

; 9. Negative: intervening unknown memory-writing call MUST NOT fold
define i8 @cse_unknown_write_neg(ptr %p) {
entry:
  %e1 = load atomic i8, ptr @scalanative_GC_helix_state monotonic, align 1
  call void @unknown_write(ptr %p)
  %e2 = load atomic i8, ptr @scalanative_GC_helix_state monotonic, align 1
  %r = add i8 %e1, %e2
  ret i8 %r
}

; 10. Negative: intervening atomic fence MUST NOT fold
define i8 @cse_fence_neg() {
entry:
  %e1 = load atomic i8, ptr @scalanative_GC_helix_state monotonic, align 1
  fence seq_cst
  %e2 = load atomic i8, ptr @scalanative_GC_helix_state monotonic, align 1
  %r = add i8 %e1, %e2
  ret i8 %r
}

; 11. Negative: intervening volatile load MUST NOT fold
define i8 @cse_volatile_load_neg(ptr %other) {
entry:
  %e1 = load atomic i8, ptr @scalanative_GC_helix_state monotonic, align 1
  %v = load volatile i8, ptr %other, align 1
  %e2 = load atomic i8, ptr @scalanative_GC_helix_state monotonic, align 1
  %s = add i8 %e1, %v
  %r = add i8 %s, %e2
  ret i8 %r
}

; 12. Negative: intervening acquire atomic load MUST NOT fold
define i8 @cse_acquire_load_neg(ptr %other) {
entry:
  %e1 = load atomic i8, ptr @scalanative_GC_helix_state monotonic, align 1
  %v = load atomic i8, ptr %other acquire, align 1
  %e2 = load atomic i8, ptr @scalanative_GC_helix_state monotonic, align 1
  %s = add i8 %e1, %v
  %r = add i8 %s, %e2
  ret i8 %r
}

; 13. Negative: intervening release atomic store to non-aliasing ptr MUST NOT fold
define i8 @cse_release_store_neg(ptr %other, i8 %val) {
entry:
  %e1 = load atomic i8, ptr @scalanative_GC_helix_state monotonic, align 1
  store atomic i8 %val, ptr %other release, align 1
  %e2 = load atomic i8, ptr @scalanative_GC_helix_state monotonic, align 1
  %r = add i8 %e1, %e2
  ret i8 %r
}

; 14. Negative: intervening cmpxchg MUST NOT fold
define i8 @cse_cmpxchg_neg(ptr %other, i8 %cmp, i8 %newv) {
entry:
  %e1 = load atomic i8, ptr @scalanative_GC_helix_state monotonic, align 1
  %cx = cmpxchg ptr %other, i8 %cmp, i8 %newv monotonic monotonic
  %old = extractvalue { i8, i1 } %cx, 0
  %e2 = load atomic i8, ptr @scalanative_GC_helix_state monotonic, align 1
  %s = add i8 %e1, %old
  %r = add i8 %s, %e2
  ret i8 %r
}

; 15. Negative: intervening atomicrmw MUST NOT fold
define i8 @cse_atomicrmw_neg(ptr %other, i8 %val) {
entry:
  %e1 = load atomic i8, ptr @scalanative_GC_helix_state monotonic, align 1
  %old = atomicrmw add ptr %other, i8 %val monotonic
  %e2 = load atomic i8, ptr @scalanative_GC_helix_state monotonic, align 1
  %s = add i8 %e1, %old
  %r = add i8 %s, %e2
  ret i8 %r
}

; 16. Negative: intervening inline asm MUST NOT fold
define i8 @cse_inline_asm_neg() {
entry:
  %e1 = load atomic i8, ptr @scalanative_GC_helix_state monotonic, align 1
  call void asm sideeffect "", "~{memory}"()
  %e2 = load atomic i8, ptr @scalanative_GC_helix_state monotonic, align 1
  %r = add i8 %e1, %e2
  ret i8 %r
}

; 17. Negative: diamond where one branch hits a safepoint MUST NOT fold at merge
define i8 @cse_diamond_one_safepoint_neg(i1 %cond) {
entry:
  %e1 = load atomic i8, ptr @scalanative_GC_helix_state monotonic, align 1
  br i1 %cond, label %cold, label %merge
cold:
  call void @may_gc()
  br label %merge
merge:
  %e2 = load atomic i8, ptr @scalanative_GC_helix_state monotonic, align 1
  %r = add i8 %e1, %e2
  ret i8 %r
}

; 18. Negative: loop backedge MUST NOT reuse entry mutable load inside loop
define i8 @cse_loop_header_neg(i32 %n) {
entry:
  %e0 = load atomic i8, ptr @scalanative_GC_helix_state monotonic, align 1
  br label %loop
loop:
  %i = phi i32 [ 0, %entry ], [ %ni, %loop ]
  %acc = phi i8 [ %e0, %entry ], [ %nacc, %loop ]
  %e1 = load atomic i8, ptr @scalanative_GC_helix_state monotonic, align 1
  call void @may_gc()
  %nacc = add i8 %acc, %e1
  %ni = add i32 %i, 1
  %cmp = icmp slt i32 %ni, %n
  br i1 %cmp, label %loop, label %exit
exit:
  ret i8 %nacc
}
IR

HELIX_OPTIMIZER_STATS=1 HELIX_OPTIMIZER_VERIFY=1 "$OPT" \
  -load-pass-plugin="$PLUGIN" \
  -passes='default<O2>' \
  -S "$TMP_DIR/state_cse.ll" -o "$TMP_DIR/out.ll" 2> "$TMP_DIR/stats.txt"

cat "$TMP_DIR/stats.txt"

count_state_loads() {
  fn="$1"
  awk "/^define .*@${fn}\(/,/^}/" "$TMP_DIR/out.ll" | grep -cE 'load (volatile |atomic )?i8, ptr .*@scalanative_GC_helix_state' || true
}

check_eq() {
  name="$1"
  got="$2"
  want="$3"
  if [ "$got" -ne "$want" ]; then
    echo "FAIL: $name (got $got state loads, want $want)" >&2
    exit 1
  fi
  echo "PASS: $name ($got loads)"
}

check_eq cse_same_bb_pos                "$(count_state_loads cse_same_bb_pos)"                1
check_eq cse_across_card_fast_diamond_pos "$(count_state_loads cse_across_card_fast_diamond_pos)" 1
check_eq cse_across_card_store_pos      "$(count_state_loads cse_across_card_store_pos)"      1
check_eq cse_across_lb_diamond_neg      "$(count_state_loads cse_across_lb_diamond_neg)"      2
check_eq cse_across_satb_diamond_neg    "$(count_state_loads cse_across_satb_diamond_neg)"    2
check_eq cse_safepoint_neg              "$(count_state_loads cse_safepoint_neg)"              2
check_eq cse_invoke_neg                 "$(count_state_loads cse_invoke_neg)"                 2
check_eq cse_state_store_neg            "$(count_state_loads cse_state_store_neg)"            2
check_eq cse_unknown_write_neg          "$(count_state_loads cse_unknown_write_neg)"          2
check_eq cse_fence_neg                  "$(count_state_loads cse_fence_neg)"                  2
check_eq cse_volatile_load_neg          "$(count_state_loads cse_volatile_load_neg)"          2
check_eq cse_acquire_load_neg           "$(count_state_loads cse_acquire_load_neg)"           2
check_eq cse_release_store_neg          "$(count_state_loads cse_release_store_neg)"          2
check_eq cse_cmpxchg_neg                "$(count_state_loads cse_cmpxchg_neg)"                2
check_eq cse_atomicrmw_neg              "$(count_state_loads cse_atomicrmw_neg)"              2
check_eq cse_inline_asm_neg             "$(count_state_loads cse_inline_asm_neg)"             2
check_eq cse_diamond_one_safepoint_neg  "$(count_state_loads cse_diamond_one_safepoint_neg)"  2
check_eq cse_loop_header_neg            "$(count_state_loads cse_loop_header_neg)"            2

grep -q 'VERIFY FAIL' "$TMP_DIR/stats.txt" && { echo "FAIL: verifier error" >&2; exit 1; }
grep -qE 'state_cse=[1-9]' "$TMP_DIR/stats.txt" || { echo "FAIL: expected state_cse >= 1" >&2; exit 1; }
grep -qE 'state_cse_merge=[1-9]' "$TMP_DIR/stats.txt" || { echo "FAIL: expected state_cse_merge >= 1" >&2; exit 1; }

# 19. Negative: cross-block merge without dominance (two distinct loads) MUST NOT fold
cat > "$TMP_DIR/nondom.ll" << 'IR'
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

%HelixState = type { i8, i8, i8, i8, i64, i64, i64, i64, ptr, ptr, ptr }
@scalanative_GC_helix_state = external global %HelixState

define i8 @cse_nondom_merge_neg(i1 %cond) {
entry:
  br i1 %cond, label %left, label %right
left:
  %ea = load atomic i8, ptr @scalanative_GC_helix_state monotonic, align 1
  br label %merge
right:
  %eb = load atomic i8, ptr @scalanative_GC_helix_state monotonic, align 1
  br label %merge
merge:
  %phi = phi i8 [ %ea, %left ], [ %eb, %right ]
  %ec = load atomic i8, ptr @scalanative_GC_helix_state monotonic, align 1
  %r = add i8 %phi, %ec
  ret i8 %r
}
IR

HELIX_OPTIMIZER_STATS=1 HELIX_OPTIMIZER_VERIFY=1 "$OPT" \
  -load-pass-plugin="$PLUGIN" \
  -passes='default<O0>' \
  -S "$TMP_DIR/nondom.ll" -o "$TMP_DIR/nondom_out.ll" 2> "$TMP_DIR/nondom_stats.txt"
cat "$TMP_DIR/nondom_stats.txt"
NONDOM_LOADS=$(awk '/^define .*@cse_nondom_merge_neg\(/,/^}/' "$TMP_DIR/nondom_out.ll" | grep -cE 'load (volatile |atomic )?i8, ptr .*@scalanative_GC_helix_state' || true)
check_eq cse_nondom_merge_neg "$NONDOM_LOADS" 3
grep -q 'VERIFY FAIL' "$TMP_DIR/nondom_stats.txt" && { echo "FAIL: nondom verifier error" >&2; exit 1; }
grep -qE 'state_cse=0([[:space:]]|$)' "$TMP_DIR/nondom_stats.txt" || { echo "FAIL: expected state_cse=0 on nondom merge" >&2; exit 1; }

echo "ALL PASS"

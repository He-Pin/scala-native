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

# 20. Positive: duplicate startup-immutable state loads in non-dominating sibling
# branches are hoisted to their nearest common dominator (entry).
# 21. Positive: GCHelixPinRefReg zero-instruction inline asm does not invalidate
# mutable state CSE.
# 22. Negative: real inline asm ("nop") or missing gc-leaf-function still
# invalidates mutable state CSE.
# 23. Negative: writing to an immutable field in the same function disables NCD
# hoisting for immutable fields.
cat > "$TMP_DIR/wb_pin_ncd.ll" << 'IR'
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

%HelixState = type { i8, i8, i8, i8, i64, i64, i64, i64, ptr, ptr, ptr }
@scalanative_GC_helix_state = external global %HelixState

define i64 @ncd_imm_sibling_pos(i1 %cond) {
entry:
  br i1 %cond, label %left, label %right
left:
  %a = load i64, ptr getelementptr inbounds (%HelixState, ptr @scalanative_GC_helix_state, i64 0, i32 6), align 8, !invariant.load !0
  br label %merge
right:
  %b = load i64, ptr getelementptr inbounds (%HelixState, ptr @scalanative_GC_helix_state, i64 0, i32 6), align 4, !invariant.load !0
  br label %merge
merge:
  %r = phi i64 [ %a, %left ], [ %b, %right ]
  ret i64 %r
}

define i64 @ncd_imm_write_neg(i1 %cond) {
entry:
  store i64 0, ptr getelementptr inbounds (%HelixState, ptr @scalanative_GC_helix_state, i64 0, i32 6), align 8
  br i1 %cond, label %left, label %right
left:
  %a = load i64, ptr getelementptr inbounds (%HelixState, ptr @scalanative_GC_helix_state, i64 0, i32 6), align 8
  br label %merge
right:
  %b = load i64, ptr getelementptr inbounds (%HelixState, ptr @scalanative_GC_helix_state, i64 0, i32 6), align 8
  br label %merge
merge:
  %r = phi i64 [ %a, %left ], [ %b, %right ]
  ret i64 %r
}

define i8 @cse_noop_pin_pos(ptr %p) {
entry:
  %a = load atomic i8, ptr @scalanative_GC_helix_state monotonic, align 1
  %pin = call ptr asm sideeffect "", "=r,0"(ptr %p) #0
  %b = load atomic i8, ptr @scalanative_GC_helix_state monotonic, align 1
  %r = add i8 %a, %b
  ret i8 %r
}

define i8 @cse_real_asm_neg(ptr %p) {
entry:
  %a = load atomic i8, ptr @scalanative_GC_helix_state monotonic, align 1
  %pin = call ptr asm sideeffect "nop", "=r,0"(ptr %p) #0
  %b = load atomic i8, ptr @scalanative_GC_helix_state monotonic, align 1
  %r = add i8 %a, %b
  ret i8 %r
}

define i8 @cse_pin_noleaf_neg(ptr %p) {
entry:
  %a = load atomic i8, ptr @scalanative_GC_helix_state monotonic, align 1
  %pin = call ptr asm sideeffect "", "=r,0"(ptr %p) #1
  %b = load atomic i8, ptr @scalanative_GC_helix_state monotonic, align 1
  %r = add i8 %a, %b
  ret i8 %r
}

attributes #0 = { nounwind memory(inaccessiblemem: readwrite) "gc-leaf-function" }
attributes #1 = { nounwind memory(inaccessiblemem: readwrite) }
!0 = !{}
IR

HELIX_OPTIMIZER_STATS=1 HELIX_OPTIMIZER_VERIFY=1 "$OPT"   -load-pass-plugin="$PLUGIN"   -passes='default<O0>'   -S "$TMP_DIR/wb_pin_ncd.ll" -o "$TMP_DIR/wb_pin_ncd_out.ll" 2> "$TMP_DIR/wb_pin_ncd_stats.txt"
cat "$TMP_DIR/wb_pin_ncd_stats.txt"
grep -q 'VERIFY FAIL' "$TMP_DIR/wb_pin_ncd_stats.txt" && { echo "FAIL: wb_pin_ncd verifier error" >&2; exit 1; }

count_fn_state_loads() {
  awk -v fn="@$1\\(" '$0 ~ "^define .*" fn, /^}/' "$TMP_DIR/wb_pin_ncd_out.ll"     | grep -cE 'load (volatile |atomic )?(i8|i64), ptr .*(@scalanative_GC_helix_state|%helix\.state\.ptr)' || true
}

check_eq ncd_imm_sibling_pos "$(count_fn_state_loads ncd_imm_sibling_pos)" 1
check_eq ncd_imm_write_neg   "$(count_fn_state_loads ncd_imm_write_neg)"   2
check_eq cse_noop_pin_pos    "$(count_fn_state_loads cse_noop_pin_pos)"    1
check_eq cse_real_asm_neg    "$(count_fn_state_loads cse_real_asm_neg)"    2
check_eq cse_pin_noleaf_neg  "$(count_fn_state_loads cse_pin_noleaf_neg)"  2

# Verify hoisted NCD load used min alignment (align 4) and DROPPED !invariant.load / !range / !tbaa
NCD_LD=$(awk '/^define .*@ncd_imm_sibling_pos\(/,/^}/' "$TMP_DIR/wb_pin_ncd_out.ll" | grep -E 'load i64, ptr')
echo "$NCD_LD" | grep -q 'align 4' || { echo "FAIL: expected min align 4 on hoisted NCD load: $NCD_LD" >&2; exit 1; }
if echo "$NCD_LD" | grep -qE '!invariant\.load|!range|!tbaa'; then
  echo "FAIL: hoisted speculative NCD load must drop !invariant.load/!range/!tbaa: $NCD_LD" >&2
  exit 1
fi

grep -qE 'state_hoisted=[1-9]' "$TMP_DIR/wb_pin_ncd_stats.txt" || { echo "FAIL: expected state_hoisted >= 1" >&2; exit 1; }
echo "PASS: NCD immutable hoisting + noop pin asm positive/negative tests"

# 24. Round 2 targeted regressions:
#   - Phase 1.5 drops !invariant.load, !range, !tbaa
#   - SyncScopeID partitions cleanly (two system-scope loads hoist; singlethread stays separate)
#   - Enclosing loop preheader hoisting from NCD (BestPH)
#   - Non-constant-offset store / atomicrmw / memcpy targeting StateGV disables immutable hoisting
#   - isNoopPinRefRegAsm rejects operand bundles and mismatched pointer/non-pointer type
cat > "$TMP_DIR/r2_regressions.ll" << 'IR'
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

%HelixState = type { i8, i8, i8, i8, i64, i64, i64, i64, ptr, ptr, ptr }
@scalanative_GC_helix_state = external global %HelixState

declare void @llvm.memcpy.p0.p0.i64(ptr noalias nocapture writeonly, ptr noalias nocapture readonly, i64, i1 immarg)

define i64 @ncd_drops_md_pos(i1 %cond) {
entry:
  br i1 %cond, label %left, label %right
left:
  %a = load i64, ptr getelementptr inbounds (%HelixState, ptr @scalanative_GC_helix_state, i64 0, i32 6), align 8, !invariant.load !0, !range !1, !tbaa !2
  br label %merge
right:
  %b = load i64, ptr getelementptr inbounds (%HelixState, ptr @scalanative_GC_helix_state, i64 0, i32 6), align 8, !invariant.load !0, !range !1, !tbaa !2
  br label %merge
merge:
  %r = phi i64 [ %a, %left ], [ %b, %right ]
  ret i64 %r
}

define i64 @ncd_syncscope_partition(i1 %c1, i1 %c2) {
entry:
  br i1 %c1, label %s1, label %rest
s1:
  %a = load atomic i64, ptr getelementptr inbounds (%HelixState, ptr @scalanative_GC_helix_state, i64 0, i32 6) unordered, align 8
  br label %exit
rest:
  br i1 %c2, label %s2, label %st
s2:
  %b = load atomic i64, ptr getelementptr inbounds (%HelixState, ptr @scalanative_GC_helix_state, i64 0, i32 6) unordered, align 8
  br label %exit
st:
  %c = load atomic i64, ptr getelementptr inbounds (%HelixState, ptr @scalanative_GC_helix_state, i64 0, i32 6) syncscope("singlethread") unordered, align 8
  br label %exit
exit:
  %r = phi i64 [ %a, %s1 ], [ %b, %s2 ], [ %c, %st ]
  ret i64 %r
}

define i64 @ncd_hoist_to_loop_preheader(i32 %n, i1 %cond) {
entry:
  br label %loop
loop:
  %i = phi i32 [ 0, %entry ], [ %ni, %latch ]
  %acc = phi i64 [ 0, %entry ], [ %nacc, %latch ]
  br i1 %cond, label %l, label %r
l:
  %a = load i64, ptr getelementptr inbounds (%HelixState, ptr @scalanative_GC_helix_state, i64 0, i32 7), align 8
  br label %latch
r:
  %b = load i64, ptr getelementptr inbounds (%HelixState, ptr @scalanative_GC_helix_state, i64 0, i32 7), align 8
  br label %latch
latch:
  %v = phi i64 [ %a, %l ], [ %b, %r ]
  %nacc = add i64 %acc, %v
  %ni = add i32 %i, 1
  %done = icmp eq i32 %ni, %n
  br i1 %done, label %exit, label %loop
exit:
  ret i64 %nacc
}

define i64 @ncd_nonconst_store_neg(i1 %cond, i64 %off) {
entry:
  %p = getelementptr i8, ptr @scalanative_GC_helix_state, i64 %off
  store i8 0, ptr %p, align 1
  br i1 %cond, label %l, label %r
l:
  %a = load i64, ptr getelementptr inbounds (%HelixState, ptr @scalanative_GC_helix_state, i64 0, i32 6), align 8
  br label %merge
r:
  %b = load i64, ptr getelementptr inbounds (%HelixState, ptr @scalanative_GC_helix_state, i64 0, i32 6), align 8
  br label %merge
merge:
  %v = phi i64 [ %a, %l ], [ %b, %r ]
  ret i64 %v
}

define i64 @ncd_memcpy_state_neg(i1 %cond, ptr %src) {
entry:
  call void @llvm.memcpy.p0.p0.i64(ptr @scalanative_GC_helix_state, ptr %src, i64 64, i1 false)
  br i1 %cond, label %l, label %r
l:
  %a = load i64, ptr getelementptr inbounds (%HelixState, ptr @scalanative_GC_helix_state, i64 0, i32 6), align 8
  br label %merge
r:
  %b = load i64, ptr getelementptr inbounds (%HelixState, ptr @scalanative_GC_helix_state, i64 0, i32 6), align 8
  br label %merge
merge:
  %v = phi i64 [ %a, %l ], [ %b, %r ]
  ret i64 %v
}

define i64 @ncd_select_state_neg(i1 %cond, i1 %c2, ptr %other) {
entry:
  %p = select i1 %c2, ptr @scalanative_GC_helix_state, ptr %other
  store i8 0, ptr %p, align 1
  br i1 %cond, label %l, label %r
l:
  %a = load i64, ptr getelementptr inbounds (%HelixState, ptr @scalanative_GC_helix_state, i64 0, i32 6), align 8
  br label %merge
r:
  %b = load i64, ptr getelementptr inbounds (%HelixState, ptr @scalanative_GC_helix_state, i64 0, i32 6), align 8
  br label %merge
merge:
  %v = phi i64 [ %a, %l ], [ %b, %r ]
  ret i64 %v
}

define i64 @ncd_wide_store_overlap_neg(i1 %cond) {
entry:
  store i32 0, ptr @scalanative_GC_helix_state, align 4
  br i1 %cond, label %l, label %r
l:
  %a = load i64, ptr getelementptr inbounds (%HelixState, ptr @scalanative_GC_helix_state, i64 0, i32 6), align 8
  br label %merge
r:
  %b = load i64, ptr getelementptr inbounds (%HelixState, ptr @scalanative_GC_helix_state, i64 0, i32 6), align 8
  br label %merge
merge:
  %v = phi i64 [ %a, %l ], [ %b, %r ]
  ret i64 %v
}

define i8 @cse_pin_bundle_neg(ptr %p) {
entry:
  %a = load atomic i8, ptr @scalanative_GC_helix_state monotonic, align 1
  %pin = call ptr asm sideeffect "", "=r,0"(ptr %p) #0 [ "deopt"(i32 0) ]
  %b = load atomic i8, ptr @scalanative_GC_helix_state monotonic, align 1
  %r = add i8 %a, %b
  ret i8 %r
}

define i8 @cse_pin_mismatched_ty_neg(i64 %x) {
entry:
  %a = load atomic i8, ptr @scalanative_GC_helix_state monotonic, align 1
  %pin = call ptr asm sideeffect "", "=r,0"(i64 %x) #0
  %b = load atomic i8, ptr @scalanative_GC_helix_state monotonic, align 1
  %r = add i8 %a, %b
  ret i8 %r
}

attributes #0 = { nounwind memory(inaccessiblemem: readwrite) "gc-leaf-function" }
!0 = !{}
!1 = !{i64 1, i64 100}
!2 = !{!3, !3, i64 0}
!3 = !{!"helix_state_tbaa", !4, i64 0}
!4 = !{!"root"}
IR

HELIX_OPTIMIZER_STATS=1 HELIX_OPTIMIZER_VERIFY=1 "$OPT"   -load-pass-plugin="$PLUGIN"   -passes='default<O0>'   -S "$TMP_DIR/r2_regressions.ll" -o "$TMP_DIR/r2_out.ll" 2> "$TMP_DIR/r2_stats.txt"
cat "$TMP_DIR/r2_stats.txt"
grep -q 'VERIFY FAIL' "$TMP_DIR/r2_stats.txt" && { echo "FAIL: r2 verifier error" >&2; exit 1; }

count_r2_loads() {
  awk -v fn="@$1\\(" '$0 ~ "^define .*" fn, /^}/' "$TMP_DIR/r2_out.ll"     | grep -cE 'load (volatile |atomic )?(i8|i64), ptr .*(@scalanative_GC_helix_state|%helix\.state\.ptr)' || true
}

check_eq ncd_drops_md_pos             "$(count_r2_loads ncd_drops_md_pos)"             1
check_eq ncd_syncscope_partition      "$(count_r2_loads ncd_syncscope_partition)"      2
check_eq ncd_hoist_to_loop_preheader  "$(count_r2_loads ncd_hoist_to_loop_preheader)"  1
check_eq ncd_nonconst_store_neg       "$(count_r2_loads ncd_nonconst_store_neg)"       2
check_eq ncd_memcpy_state_neg         "$(count_r2_loads ncd_memcpy_state_neg)"         2
check_eq ncd_select_state_neg         "$(count_r2_loads ncd_select_state_neg)"         2
check_eq ncd_wide_store_overlap_neg   "$(count_r2_loads ncd_wide_store_overlap_neg)"   2
check_eq cse_pin_bundle_neg           "$(count_r2_loads cse_pin_bundle_neg)"           2
check_eq cse_pin_mismatched_ty_neg    "$(count_r2_loads cse_pin_mismatched_ty_neg)"    2

MD_LD=$(awk '/^define .*@ncd_drops_md_pos\(/,/^}/' "$TMP_DIR/r2_out.ll" | grep -E 'load i64, ptr')
if echo "$MD_LD" | grep -qE '!invariant\.load|!range|!tbaa'; then
  echo "FAIL: ncd_drops_md_pos kept unsafe metadata: $MD_LD" >&2
  exit 1
fi

# Verify singlethread syncscope load stayed preserved in ncd_syncscope_partition
ST_SS=$(awk '/^define .*@ncd_syncscope_partition\(/,/^}/' "$TMP_DIR/r2_out.ll" | grep -c 'syncscope("singlethread")' || true)
check_eq ncd_syncscope_singlethread_kept "$ST_SS" 1

# Verify hoisted load in ncd_hoist_to_loop_preheader landed in entry (preheader), not loop
PH_LD=$(awk '/^define .*@ncd_hoist_to_loop_preheader\(/,/^loop:/' "$TMP_DIR/r2_out.ll" | grep -c 'load i64, ptr' || true)
check_eq ncd_hoist_to_loop_preheader_in_entry "$PH_LD" 1
echo "PASS: Round 2 NCD metadata, syncscope, loop preheader, StateGV write guards, and pin asm rejections"

echo "ALL PASS"

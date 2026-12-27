#!/usr/bin/env sh
# SPDX-License-Identifier: Apache-2.0
#
# Copyright 2026 Scala Native Contributors
#
# Objects whose allocation is in sight (HelixFreshObjects.h): the length of a
# new array is the argument of its allocation, and an object that is only
# written to disappears together with its barriers. Checks what goes and what
# stays, then runs the module natively with and without the step.
set -eu

SCRIPT_DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
LLVM_BIN="${LLVM_BIN:-/usr/lib/llvm-16/bin}"
LLVM_MAJOR="${LLVM_MAJOR:-16}"
OPT="$LLVM_BIN/opt"
CLANG="$LLVM_BIN/clang"

for tool in "$OPT" "$CLANG"; do
  if [ ! -x "$tool" ]; then
    echo "error: $tool not found" >&2
    exit 1
  fi
done

PLUGIN="${1:-}"
if [ -z "$PLUGIN" ]; then
  BUILD_OUT=$(sh "$SCRIPT_DIR/build.sh" --target statepoint --llvm-major "$LLVM_MAJOR")
  PLUGIN=$(printf '%s\n' "$BUILD_OUT" | tail -n 1)
fi
if [ ! -f "$PLUGIN" ]; then
  echo "error: plugin not found at $PLUGIN" >&2
  exit 1
fi

WORK_DIR=$(mktemp -d)
trap 'rm -rf "$WORK_DIR"' EXIT

fail() {
  echo "FAIL: $1" >&2
  exit 1
}

cat > "$WORK_DIR/types.ll" << 'EOF_T'
%state = type { i8, i8, i64 }
@state = external global %state
@class = external global i64
@scalanative_GC_helix_state = external global { i64, ptr }
@cards = external global ptr

declare ptr @scalanative_GC_alloc_small(ptr, i64) "helix-alloc-class-base"="class"
declare ptr @scalanative_GC_alloc_array(ptr, i64, i64) "helix-alloc-class-base"="class"
declare void @scalanative_GC_helix_satb_barrier(ptr) "gc-leaf-function"
declare void @keep(ptr addrspace(1))
declare void @bad_index()
declare void @llvm.memset.p1.i64(ptr addrspace(1), i8, i64, i1)
declare void @llvm.memcpy.p1.p1.i64(ptr addrspace(1), ptr addrspace(1), i64, i1)
declare i32 @__gxx_personality_v0(...)
EOF_T

{ cat "$WORK_DIR/types.ll"; cat << 'EOF_T'
; --- The length ---

; The bounds check of a write to a new array folds.
define i32 @length_const() gc "statepoint-example" {
entry:
  %a = call ptr addrspace(1) @scalanative_GC_alloc_array(ptr @class, i64 3, i64 4)
  %lp = getelementptr i8, ptr addrspace(1) %a, i64 8
  %len = load i32, ptr addrspace(1) %lp, align 4
  %ok = icmp ugt i32 %len, 2
  br i1 %ok, label %write, label %bad
write:
  %ep = getelementptr i8, ptr addrspace(1) %a, i64 24
  store i32 7, ptr addrspace(1) %ep, align 4
  call void @keep(ptr addrspace(1) %a)
  %v = load i32, ptr addrspace(1) %ep, align 4
  ret i32 %v
bad:
  call void @bad_index()
  ret i32 -1
}

; Read through the raw address, with an unknown length.
define i32 @length_any(i32 %n) gc "statepoint-example" {
entry:
  %n64 = zext i32 %n to i64
  %a = call ptr addrspace(1) @scalanative_GC_alloc_array(ptr @class, i64 %n64, i64 4)
  call void @keep(ptr addrspace(1) %a)
  %raw = addrspacecast ptr addrspace(1) %a to ptr
  %lp = getelementptr i8, ptr %raw, i64 8
  %len = load i32, ptr %lp, align 4
  ret i32 %len
}

; Neither the element size next to it nor a wider read is the length, and in an
; object the word is a field.
define i32 @length_other(i64 %i) gc "statepoint-example" {
entry:
  %a = call ptr addrspace(1) @scalanative_GC_alloc_array(ptr @class, i64 3, i64 4)
  %sp = getelementptr i8, ptr addrspace(1) %a, i64 12
  %stride = load i32, ptr addrspace(1) %sp, align 4
  %lp = getelementptr i8, ptr addrspace(1) %a, i64 8
  %both = load i64, ptr addrspace(1) %lp, align 8
  %xp = getelementptr i8, ptr addrspace(1) %a, i64 %i
  %x = load i32, ptr addrspace(1) %xp, align 4
  %o = call ptr addrspace(1) @scalanative_GC_alloc_small(ptr @class, i64 16)
  %fp = getelementptr i8, ptr addrspace(1) %o, i64 8
  store i32 5, ptr addrspace(1) %fp, align 4
  call void @keep(ptr addrspace(1) %o)
  %f = load i32, ptr addrspace(1) %fp, align 4
  %b = trunc i64 %both to i32
  %r0 = add i32 %stride, %b
  %r1 = add i32 %r0, %x
  %r2 = add i32 %r1, %f
  ret i32 %r2
}

; --- Objects without a use ---

; %inner is only stored to %outer, which nobody reads: both go. So do the
; barrier before the write, the mark of the card, and the null test.
define i32 @unused(i32 %v) gc "statepoint-example" {
entry:
  %inner = call ptr addrspace(1) @scalanative_GC_alloc_small(ptr @class, i64 16)
  %vp = getelementptr i8, ptr addrspace(1) %inner, i64 8
  store i32 %v, ptr addrspace(1) %vp, align 4
  %outer = call ptr addrspace(1) @scalanative_GC_alloc_small(ptr @class, i64 24)
  call void @llvm.memset.p1.i64(ptr addrspace(1) %outer, i8 0, i64 8, i1 false)
  %slot = getelementptr i8, ptr addrspace(1) %outer, i64 16
  %raw = addrspacecast ptr addrspace(1) %slot to ptr
  %null = icmp eq ptr addrspace(1) %outer, null
  br i1 %null, label %npe, label %write
write:
  %flag = load i8, ptr @state, align 8
  %marking = icmp ne i8 %flag, 0
  br i1 %marking, label %satb, label %plain
satb:
  call void @scalanative_GC_helix_satb_barrier(ptr %raw)
  br label %plain
plain:
  store ptr addrspace(1) %inner, ptr %raw, align 8
  %table = load ptr, ptr getelementptr ({ i64, ptr }, ptr @scalanative_GC_helix_state, i32 0, i32 1), align 8
  %bits = ptrtoint ptr %raw to i64
  %index = lshr i64 %bits, 9
  %card = getelementptr i8, ptr %table, i64 %index
  store i8 1, ptr %card, align 1
  %r = add i32 %v, 1
  ret i32 %r
npe:
  ret i32 -1
}

; The handler stays, it has another way in. An array of 2 that is filled.
define i32 @unused_invoke(i32 %v) gc "statepoint-example" personality ptr @__gxx_personality_v0 {
entry:
  %a = invoke ptr addrspace(1) @scalanative_GC_alloc_array(ptr @class, i64 2, i64 4)
         to label %write unwind label %lp
write:
  %ep = getelementptr i8, ptr addrspace(1) %a, i64 16
  store i32 %v, ptr addrspace(1) %ep, align 4
  invoke void @bad_index() to label %done unwind label %lp
done:
  ret i32 %v
lp:
  %at = phi i32 [ 1, %entry ], [ 2, %write ]
  %e = landingpad { ptr, i32 } cleanup
  ret i32 %at
}

; --- Objects that stay ---

; Something reads, compares, copies or passes on each of these, or its size is
; large or unknown.
define i32 @used_read(i32 %v) gc "statepoint-example" {
  %o = call ptr addrspace(1) @scalanative_GC_alloc_small(ptr @class, i64 16)
  %fp = getelementptr i8, ptr addrspace(1) %o, i64 8
  store i32 %v, ptr addrspace(1) %fp, align 4
  %r = load i32, ptr addrspace(1) %fp, align 4
  ret i32 %r
}
define i32 @used_stored(ptr addrspace(1) %to) gc "statepoint-example" {
  %o = call ptr addrspace(1) @scalanative_GC_alloc_small(ptr @class, i64 16)
  store ptr addrspace(1) %o, ptr addrspace(1) %to, align 8
  ret i32 0
}
define i1 @used_compared(ptr addrspace(1) %x) gc "statepoint-example" {
  %o = call ptr addrspace(1) @scalanative_GC_alloc_small(ptr @class, i64 16)
  %same = icmp eq ptr addrspace(1) %o, %x
  ret i1 %same
}
define i32 @used_source(ptr addrspace(1) %to) gc "statepoint-example" {
  %o = call ptr addrspace(1) @scalanative_GC_alloc_small(ptr @class, i64 16)
  call void @llvm.memcpy.p1.p1.i64(ptr addrspace(1) %to, ptr addrspace(1) %o, i64 16, i1 false)
  ret i32 0
}
define i64 @used_address() gc "statepoint-example" {
  %o = call ptr addrspace(1) @scalanative_GC_alloc_small(ptr @class, i64 16)
  %bits = ptrtoint ptr addrspace(1) %o to i64
  %page = lshr i64 %bits, 12
  ret i64 %page
}
define ptr addrspace(1) @used_phi(i1 %c, ptr addrspace(1) %x) gc "statepoint-example" {
entry:
  %o = call ptr addrspace(1) @scalanative_GC_alloc_small(ptr @class, i64 16)
  br i1 %c, label %a, label %b
a:
  br label %b
b:
  %p = phi ptr addrspace(1) [ %o, %entry ], [ %x, %a ]
  ret ptr addrspace(1) %p
}
define i32 @used_volatile() gc "statepoint-example" {
  %o = call ptr addrspace(1) @scalanative_GC_alloc_small(ptr @class, i64 16)
  %fp = getelementptr i8, ptr addrspace(1) %o, i64 8
  store volatile i32 1, ptr addrspace(1) %fp, align 4
  ret i32 0
}
define ptr addrspace(1) @used_select(i1 %c, ptr addrspace(1) %x) gc "statepoint-example" {
  %o = call ptr addrspace(1) @scalanative_GC_alloc_small(ptr @class, i64 16)
  %p = select i1 %c, ptr addrspace(1) %o, ptr addrspace(1) %x
  ret ptr addrspace(1) %p
}
define i32 @used_atomic() gc "statepoint-example" {
  %o = call ptr addrspace(1) @scalanative_GC_alloc_small(ptr @class, i64 16)
  %fp = getelementptr i8, ptr addrspace(1) %o, i64 8
  %old = atomicrmw add ptr addrspace(1) %fp, i32 1 seq_cst
  ret i32 %old
}
; Each writes a byte at an address made from that of the object, as marking a
; card does, but none of them marks a card.
define void @used_shift() gc "statepoint-example" {
  %o = call ptr addrspace(1) @scalanative_GC_alloc_small(ptr @class, i64 16)
  %table = load ptr, ptr getelementptr ({ i64, ptr }, ptr @scalanative_GC_helix_state, i32 0, i32 1), align 8
  %bits = ptrtoint ptr addrspace(1) %o to i64
  %index = lshr i64 %bits, 12
  %byte = getelementptr i8, ptr %table, i64 %index
  store i8 1, ptr %byte, align 1
  ret void
}
define void @used_byte(i8 %v) gc "statepoint-example" {
  %o = call ptr addrspace(1) @scalanative_GC_alloc_small(ptr @class, i64 16)
  %table = load ptr, ptr getelementptr ({ i64, ptr }, ptr @scalanative_GC_helix_state, i32 0, i32 1), align 8
  %bits = ptrtoint ptr addrspace(1) %o to i64
  %index = lshr i64 %bits, 9
  %byte = getelementptr i8, ptr %table, i64 %index
  store i8 %v, ptr %byte, align 1
  ret void
}
define void @used_table(ptr %table) gc "statepoint-example" {
  %o = call ptr addrspace(1) @scalanative_GC_alloc_small(ptr @class, i64 16)
  %bits = ptrtoint ptr addrspace(1) %o to i64
  %index = lshr i64 %bits, 9
  %byte = getelementptr i8, ptr %table, i64 %index
  store i8 1, ptr %byte, align 1
  ret void
}
define void @used_own_table() gc "statepoint-example" {
  %o = call ptr addrspace(1) @scalanative_GC_alloc_small(ptr @class, i64 16)
  %table = load ptr, ptr @cards, align 8
  %bits = ptrtoint ptr addrspace(1) %o to i64
  %index = lshr i64 %bits, 9
  %byte = getelementptr i8, ptr %table, i64 %index
  store i8 1, ptr %byte, align 1
  ret void
}
; The bundle is a use of the object as well.
define void @used_bundle() gc "statepoint-example" {
  %o = call ptr addrspace(1) @scalanative_GC_alloc_small(ptr @class, i64 16)
  %slot = addrspacecast ptr addrspace(1) %o to ptr
  call void @scalanative_GC_helix_satb_barrier(ptr %slot) [ "deopt"(ptr addrspace(1) %o) ]
  ret void
}
define i32 @large() gc "statepoint-example" {
  %a = call ptr addrspace(1) @scalanative_GC_alloc_array(ptr @class, i64 2000000000, i64 8)
  ret i32 0
}
define i32 @unknown_size(i64 %n) gc "statepoint-example" {
  %a = call ptr addrspace(1) @scalanative_GC_alloc_array(ptr @class, i64 %n, i64 8)
  ret i32 0
}
EOF_T
} > "$WORK_DIR/fresh.ll"

"$OPT" -load-pass-plugin="$PLUGIN" -passes='function(helix-fresh-objects)' \
  -verify-each -S "$WORK_DIR/fresh.ll" -o "$WORK_DIR/on.ll"
HELIX_SP_FRESH_FOLD=0 "$OPT" -load-pass-plugin="$PLUGIN" \
  -passes='function(helix-fresh-objects)' -S "$WORK_DIR/fresh.ll" \
  -o "$WORK_DIR/off.ll"

# `body <on|off> <function>`
body() {
  sed -n "/^define .*@$2(/,/^}/p" "$WORK_DIR/$1.ll"
}
# `count <on|off> <function> <pattern>`
count() {
  body "$1" "$2" | grep -c "$3" || true
}

[ "$(count on length_const 'load i32.*%lp')" = 0 ] || fail "length_const: length still read"
body on length_const | grep -q 'icmp ugt i32 3, 2' || fail "length_const: not the length"
[ "$(count on length_any 'load')" = 0 ] || fail "length_any: length still read"
body on length_any | grep -q 'trunc i64 %n64 to i32' || fail "length_any: not the length"
[ "$(count on length_other ' = load')" = 4 ] || fail "length_other: a read was lost"
echo "PASS: length"

for f in unused unused_invoke; do
  [ "$(count off $f 'scalanative_GC_alloc')" -ge 1 ] || fail "$f: gone with the step off"
  [ "$(count on $f 'scalanative_GC_alloc')" = 0 ] || fail "$f: still allocates"
  [ "$(count on $f 'store')" = 0 ] || fail "$f: still written to"
done
for left in satb_barrier memset lshr ptrtoint; do
  [ "$(count on unused $left)" = 0 ] || fail "unused: $left left behind"
done
body on unused | grep -q 'br i1 false' || fail "unused: wrong null test"
body on unused_invoke | grep -q 'ret i32 2\|phi i32 \[ 2, %write \]' ||
  fail "unused_invoke: the handler has a predecessor that is gone"
echo "PASS: unused"

for f in used_read used_stored used_compared used_source used_address used_phi \
  used_volatile used_select used_atomic used_shift used_byte used_table \
  used_own_table used_bundle large \
  unknown_size; do
  [ "$(count on $f 'scalanative_GC_alloc')" = 1 ] || fail "$f: allocation removed"
done
echo "PASS: used"

# The first write of a field of a new object goes without its barrier, any other
# keeps it. The name says how many are left.
{ cat "$WORK_DIR/types.ll"; cat << 'EOF_B'
declare void @scalanative_GC_helix_satb_barrier_wide(ptr) "gc-leaf-function"
declare void @keep_raw(ptr)

; Two fields, each written once, with the object read, tested and its card
; marked in between.
define void @first_0(ptr addrspace(1) %x) gc "statepoint-example" {
  %o = call ptr addrspace(1) @scalanative_GC_alloc_small(ptr @class, i64 24)
  %p1 = getelementptr i8, ptr addrspace(1) %o, i64 8
  %s1 = addrspacecast ptr addrspace(1) %p1 to ptr
  %p2 = getelementptr i8, ptr addrspace(1) %o, i64 16
  %s2 = addrspacecast ptr addrspace(1) %p2 to ptr
  call void @scalanative_GC_helix_satb_barrier_wide(ptr %s1)
  store ptr addrspace(1) %x, ptr %s1, align 8
  %table = load ptr, ptr getelementptr ({ i64, ptr }, ptr @scalanative_GC_helix_state, i32 0, i32 1), align 8
  %bits = ptrtoint ptr %s1 to i64
  %index = lshr i64 %bits, 9
  %card = getelementptr i8, ptr %table, i64 %index
  store i8 1, ptr %card, align 1
  %back = load ptr addrspace(1), ptr %s1, align 8
  %null = icmp eq ptr addrspace(1) %o, null
  call void @scalanative_GC_helix_satb_barrier_wide(ptr %s2)
  store ptr addrspace(1) %back, ptr %s2, align 8
  call void @keep(ptr addrspace(1) %o)
  ret void
}
; The second write of the same field keeps its barrier. One of null leaves the
; field as it was.
define void @second_1(ptr addrspace(1) %x) gc "statepoint-example" {
  %o = call ptr addrspace(1) @scalanative_GC_alloc_small(ptr @class, i64 24)
  %p = getelementptr i8, ptr addrspace(1) %o, i64 8
  %s = addrspacecast ptr addrspace(1) %p to ptr
  call void @scalanative_GC_helix_satb_barrier_wide(ptr %s)
  store ptr addrspace(1) null, ptr %s, align 8
  call void @scalanative_GC_helix_satb_barrier_wide(ptr %s)
  store ptr addrspace(1) %x, ptr %s, align 8
  call void @scalanative_GC_helix_satb_barrier_wide(ptr %s)
  store ptr addrspace(1) null, ptr %s, align 8
  call void @keep(ptr addrspace(1) %o)
  ret void
}
; Fields of four bytes next to each other. A write of eight covers both.
define void @narrow_1(i32 %x, i64 %y) gc "statepoint-example" {
  %o = call ptr addrspace(1) @scalanative_GC_alloc_small(ptr @class, i64 24)
  %p = getelementptr i8, ptr addrspace(1) %o, i64 16
  %s = addrspacecast ptr addrspace(1) %p to ptr
  %q = getelementptr i8, ptr addrspace(1) %o, i64 12
  store i32 %x, ptr addrspace(1) %q, align 4
  call void @scalanative_GC_helix_satb_barrier(ptr %s)
  store i32 %x, ptr %s, align 4
  store i64 %y, ptr addrspace(1) %q, align 4
  call void @scalanative_GC_helix_satb_barrier(ptr %s)
  store i32 %x, ptr %s, align 4
  call void @keep(ptr addrspace(1) %o)
  ret void
}
; Written on one of the ways to the barrier.
define void @branch_1(i1 %c, ptr addrspace(1) %x) gc "statepoint-example" {
entry:
  %o = call ptr addrspace(1) @scalanative_GC_alloc_small(ptr @class, i64 24)
  %p = getelementptr i8, ptr addrspace(1) %o, i64 8
  %s = addrspacecast ptr addrspace(1) %p to ptr
  br i1 %c, label %a, label %b
a:
  call void @scalanative_GC_helix_satb_barrier_wide(ptr %s)
  store ptr addrspace(1) %x, ptr %s, align 8
  br label %b
b:
  call void @scalanative_GC_helix_satb_barrier_wide(ptr %s)
  store ptr addrspace(1) %x, ptr %s, align 8
  call void @keep(ptr addrspace(1) %o)
  ret void
}
; The write behind the barrier comes before it in the next turn.
define void @loop_1(i1 %c, ptr addrspace(1) %x) gc "statepoint-example" {
entry:
  %o = call ptr addrspace(1) @scalanative_GC_alloc_small(ptr @class, i64 24)
  %p = getelementptr i8, ptr addrspace(1) %o, i64 8
  %s = addrspacecast ptr addrspace(1) %p to ptr
  br label %again
again:
  call void @scalanative_GC_helix_satb_barrier_wide(ptr %s)
  store ptr addrspace(1) %x, ptr %s, align 8
  br i1 %c, label %again, label %out
out:
  call void @keep(ptr addrspace(1) %o)
  ret void
}
; Every turn has an object of its own.
define void @fill_0(i1 %c, i1 %d, ptr addrspace(1) %x) gc "statepoint-example" {
entry:
  br label %again
again:
  %o = call ptr addrspace(1) @scalanative_GC_alloc_small(ptr @class, i64 24)
  %p = getelementptr i8, ptr addrspace(1) %o, i64 8
  %s = addrspacecast ptr addrspace(1) %p to ptr
  br i1 %d, label %write, label %next
write:
  call void @scalanative_GC_helix_satb_barrier_wide(ptr %s)
  store ptr addrspace(1) %x, ptr %s, align 8
  call void @keep(ptr addrspace(1) %o)
  br label %next
next:
  br i1 %c, label %again, label %out
out:
  ret void
}
; An element at an unknown index is the first write or any later one.
define void @index_1(i64 %i, i64 %j, ptr addrspace(1) %x) gc "statepoint-example" {
  %a = call ptr addrspace(1) @scalanative_GC_alloc_array(ptr @class, i64 8, i64 8)
  %r = addrspacecast ptr addrspace(1) %a to ptr
  %p = getelementptr ptr, ptr %r, i64 %i
  %q = getelementptr ptr, ptr %r, i64 %j
  call void @scalanative_GC_helix_satb_barrier_wide(ptr %p)
  store ptr addrspace(1) %x, ptr %p, align 8
  call void @scalanative_GC_helix_satb_barrier_wide(ptr %q)
  store ptr addrspace(1) %x, ptr %q, align 8
  call void @keep(ptr addrspace(1) %a)
  ret void
}
; Someone else may have written the field: the object, or an address in it,
; was passed on, stored, merged with another one, or turned into a number.
define void @called_1(ptr addrspace(1) %x) gc "statepoint-example" {
  %o = call ptr addrspace(1) @scalanative_GC_alloc_small(ptr @class, i64 24)
  %p = getelementptr i8, ptr addrspace(1) %o, i64 8
  %s = addrspacecast ptr addrspace(1) %p to ptr
  call void @keep(ptr addrspace(1) %o)
  call void @scalanative_GC_helix_satb_barrier_wide(ptr %s)
  store ptr addrspace(1) %x, ptr %s, align 8
  ret void
}
define void @inner_1(ptr addrspace(1) %x) gc "statepoint-example" {
  %o = call ptr addrspace(1) @scalanative_GC_alloc_small(ptr @class, i64 24)
  %p = getelementptr i8, ptr addrspace(1) %o, i64 8
  %s = addrspacecast ptr addrspace(1) %p to ptr
  call void @keep_raw(ptr %s)
  call void @scalanative_GC_helix_satb_barrier_wide(ptr %s)
  store ptr addrspace(1) %x, ptr %s, align 8
  ret void
}
define void @stored_1(ptr addrspace(1) %x, ptr %to) gc "statepoint-example" {
  %o = call ptr addrspace(1) @scalanative_GC_alloc_small(ptr @class, i64 24)
  %p = getelementptr i8, ptr addrspace(1) %o, i64 8
  %s = addrspacecast ptr addrspace(1) %p to ptr
  store ptr addrspace(1) %o, ptr %to, align 8
  call void @scalanative_GC_helix_satb_barrier_wide(ptr %s)
  store ptr addrspace(1) %x, ptr %s, align 8
  ret void
}
define void @number_1(ptr addrspace(1) %x, ptr %to) gc "statepoint-example" {
  %o = call ptr addrspace(1) @scalanative_GC_alloc_small(ptr @class, i64 24)
  %p = getelementptr i8, ptr addrspace(1) %o, i64 8
  %s = addrspacecast ptr addrspace(1) %p to ptr
  %bits = ptrtoint ptr addrspace(1) %o to i64
  store i64 %bits, ptr %to, align 8
  call void @scalanative_GC_helix_satb_barrier_wide(ptr %s)
  store ptr addrspace(1) %x, ptr %s, align 8
  ret void
}
define void @atomic_1(ptr addrspace(1) %x, i64 %v) gc "statepoint-example" {
  %o = call ptr addrspace(1) @scalanative_GC_alloc_small(ptr @class, i64 24)
  %p = getelementptr i8, ptr addrspace(1) %o, i64 8
  %s = addrspacecast ptr addrspace(1) %p to ptr
  %old = atomicrmw xchg ptr %s, i64 %v seq_cst
  call void @scalanative_GC_helix_satb_barrier_wide(ptr %s)
  store ptr addrspace(1) %x, ptr %s, align 8
  ret void
}
define void @copied_1(ptr addrspace(1) %x) gc "statepoint-example" {
  %o = call ptr addrspace(1) @scalanative_GC_alloc_small(ptr @class, i64 24)
  %p = getelementptr i8, ptr addrspace(1) %o, i64 8
  %s = addrspacecast ptr addrspace(1) %p to ptr
  call void @llvm.memcpy.p1.p1.i64(ptr addrspace(1) %p, ptr addrspace(1) %x, i64 8, i1 false)
  call void @scalanative_GC_helix_satb_barrier_wide(ptr %s)
  store ptr addrspace(1) %x, ptr %s, align 8
  call void @keep(ptr addrspace(1) %o)
  ret void
}
define void @select_1(i1 %c, ptr addrspace(1) %x) gc "statepoint-example" {
  %o = call ptr addrspace(1) @scalanative_GC_alloc_small(ptr @class, i64 24)
  %p = getelementptr i8, ptr addrspace(1) %o, i64 8
  %s = addrspacecast ptr addrspace(1) %p to ptr
  %e = select i1 %c, ptr addrspace(1) %p, ptr addrspace(1) %x
  store ptr addrspace(1) %x, ptr addrspace(1) %e, align 8
  call void @scalanative_GC_helix_satb_barrier_wide(ptr %s)
  store ptr addrspace(1) %x, ptr %s, align 8
  ret void
}
; The PHI node knows the object on the way from %a only.
define void @phi_1(i1 %c, ptr addrspace(1) %x) gc "statepoint-example" {
entry:
  %o = call ptr addrspace(1) @scalanative_GC_alloc_small(ptr @class, i64 24)
  %p = getelementptr i8, ptr addrspace(1) %o, i64 8
  %s = addrspacecast ptr addrspace(1) %p to ptr
  br i1 %c, label %a, label %b
a:
  call void @scalanative_GC_helix_satb_barrier_wide(ptr %s)
  store ptr addrspace(1) null, ptr %s, align 8
  br label %b
b:
  %e = phi ptr addrspace(1) [ %x, %entry ], [ %p, %a ]
  store ptr addrspace(1) %x, ptr addrspace(1) %e, align 8
  call void @scalanative_GC_helix_satb_barrier_wide(ptr %s)
  store ptr addrspace(1) %x, ptr %s, align 8
  ret void
}
; The invoke gives its result to a PHI node on the edge out of itself.
define void @invoke_1(ptr addrspace(1) %x) gc "statepoint-example" personality ptr @__gxx_personality_v0 {
entry:
  %o = invoke ptr addrspace(1) @scalanative_GC_alloc_small(ptr @class, i64 24)
         to label %write unwind label %lp
write:
  %e = phi ptr addrspace(1) [ %o, %entry ]
  %q = getelementptr i8, ptr addrspace(1) %e, i64 8
  store ptr addrspace(1) %x, ptr addrspace(1) %q, align 8
  %p = getelementptr i8, ptr addrspace(1) %o, i64 8
  %s = addrspacecast ptr addrspace(1) %p to ptr
  call void @scalanative_GC_helix_satb_barrier_wide(ptr %s)
  store ptr addrspace(1) %x, ptr %s, align 8
  ret void
lp:
  %l = landingpad { ptr, i32 } cleanup
  ret void
}
define void @invoke_0(ptr addrspace(1) %x) gc "statepoint-example" personality ptr @__gxx_personality_v0 {
entry:
  %o = invoke ptr addrspace(1) @scalanative_GC_alloc_small(ptr @class, i64 24)
         to label %write unwind label %lp
write:
  %p = getelementptr i8, ptr addrspace(1) %o, i64 8
  %s = addrspacecast ptr addrspace(1) %p to ptr
  call void @scalanative_GC_helix_satb_barrier_wide(ptr %s)
  store ptr addrspace(1) %x, ptr %s, align 8
  call void @keep(ptr addrspace(1) %o)
  ret void
lp:
  %l = landingpad { ptr, i32 } cleanup
  ret void
}
EOF_B
} > "$WORK_DIR/barriers.ll"
for m in on:1 off:0; do
  HELIX_SP_FRESH_FOLD=${m#*:} "$OPT" -load-pass-plugin="$PLUGIN" \
    -passes='function(helix-fresh-objects)' -verify-each \
    -S "$WORK_DIR/barriers.ll" -o "$WORK_DIR/${m%:*}.ll.b"
  mv "$WORK_DIR/${m%:*}.ll.b" "$WORK_DIR/barriers-${m%:*}.ll"
done
for f in $(sed -n 's/^define .*@\([a-z]*_[0-9]\)(.*/\1/p' "$WORK_DIR/barriers.ll"); do
  left=$(count barriers-on "$f" 'call void @scalanative_GC_helix_satb_barrier')
  [ "$left" = "${f#*_}" ] || fail "$f: $left barriers left"
  [ "$(count barriers-off "$f" 'store')" = "$(count barriers-on "$f" 'store')" ] ||
    fail "$f: a write was lost"
  [ "$(count barriers-off "$f" 'call void @scalanative_GC_helix_satb_barrier')" -gt 0 ] ||
    fail "$f: no barrier with the step off"
done
# Nothing is known of the fields when calls may return more than once.
sed 's/"helix-alloc-class-base"="class"/& "helix-code-runs-again"/' \
  "$WORK_DIR/barriers.ll" > "$WORK_DIR/again.ll"
"$OPT" -load-pass-plugin="$PLUGIN" -passes='function(helix-fresh-objects)' \
  -S "$WORK_DIR/again.ll" -o "$WORK_DIR/again.out.ll"
[ "$(grep -c 'call void @scalanative_GC_helix_satb_barrier' "$WORK_DIR/again.out.ll")" = \
  "$(grep -c 'call void @scalanative_GC_helix_satb_barrier' "$WORK_DIR/again.ll")" ] ||
  fail "again: a barrier was dropped"
echo "PASS: first write"

# LLVM removes the array along with the object that refers to it when it knows
# that the allocator does nothing else.
cat > "$WORK_DIR/along.ll" <<'EOF_ALONG'
@class = external global i64
declare ptr @scalanative_GC_alloc_small(ptr, i64) "helix-alloc-class-base"="class"
declare ptr @scalanative_GC_alloc_array(ptr, i64, i64) nounwind willreturn readnone "helix-alloc-class-base"="class"
define void @along() gc "statepoint-example" {
  %i = call ptr addrspace(1) @scalanative_GC_alloc_array(ptr @class, i64 3, i64 4)
  %o = call ptr addrspace(1) @scalanative_GC_alloc_small(ptr @class, i64 16)
  store ptr addrspace(1) %i, ptr addrspace(1) %o
  ret void
}
EOF_ALONG
"$OPT" -load-pass-plugin="$PLUGIN" -passes='function(helix-fresh-objects)' \
  -S "$WORK_DIR/along.ll" -o "$WORK_DIR/along.out.ll" || fail "along: crashed"
! grep -q 'call .*@scalanative_GC_alloc' "$WORK_DIR/along.out.ll" ||
  fail "along: still allocates"
echo "PASS: along"

# Without the layout on the declaration, or in a function that this collector
# does not manage, nothing is known.
sed 's/ "helix-alloc-class-base"="class"//' "$WORK_DIR/fresh.ll" > "$WORK_DIR/plain.ll"
sed 's/ gc "statepoint-example"//' "$WORK_DIR/fresh.ll" > "$WORK_DIR/unmanaged.ll"
for m in plain unmanaged; do
  "$OPT" -load-pass-plugin="$PLUGIN" -passes='function(helix-fresh-objects)' \
    -S "$WORK_DIR/$m.ll" -o "$WORK_DIR/$m.out.ll"
  [ "$(grep -c 'call .*@scalanative_GC_alloc\|invoke .*@scalanative_GC_alloc' "$WORK_DIR/$m.out.ll")" = \
    "$(grep -c 'call .*@scalanative_GC_alloc\|invoke .*@scalanative_GC_alloc' "$WORK_DIR/$m.ll")" ] ||
    fail "$m: allocation removed"
done
echo "PASS: gated"

# The same results from fewer allocations.
cat > "$WORK_DIR/driver.c" << 'EOF_C'
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
struct { char marking, evac; int64_t base; } state = {1, 0, 0};
int64_t class;
static int allocs, satbs;
static char *table;
struct { int64_t flags; char *cards; } scalanative_GC_helix_state;
char *cards;
void *scalanative_GC_alloc_small(void *c, int64_t size) {
  allocs++;
  int64_t *o = calloc(1, size + 8);
  o[0] = (intptr_t)c;
  return o;
}
void *scalanative_GC_alloc_array(void *c, int64_t length, int64_t stride) {
  allocs++;
  if (length > 100) return 0;
  char *a = calloc(1, 16 + length * stride);
  *(int64_t *)a = (intptr_t)c;
  ((int32_t *)a)[2] = (int32_t)length;
  ((int32_t *)a)[3] = (int32_t)stride;
  return a;
}
void scalanative_GC_helix_satb_barrier(void *slot) { satbs++; }
void keep(void *o) { __asm__ volatile("" : : "r"(o) : "memory"); }
void bad_index(void) {}
int __gxx_personality_v0() { abort(); }
int length_const(void), length_any(int), length_other(int64_t);
int unused(int), unused_invoke(int), used_read(int), used_stored(void *);
int main(int argc, char **argv) {
  int want = atoi(argv[1]);
  void *slot = 0;
  /* Every address has a byte in the biased table: one page for all of them. */
  uintptr_t here = (uintptr_t)malloc(1);
  table = calloc(1, 1 << 20);
  scalanative_GC_helix_state.cards = table + (1 << 19) - (here >> 9);
  if (length_const() != 7) return 1;
  if (length_any(9) != 9) return 2;
  if (length_other(8) != 4 + 3 + 3 + 5) return 3;
  allocs = 0;
  if (unused(41) != 42 || unused_invoke(5) != 5) return 4;
  if (allocs != want || satbs != (want ? 1 : 0)) return 5;
  if (used_read(6) != 6 || used_stored(&slot) != 0 || !slot) return 6;
  if (allocs != want + 2) return 7;
  return 0;
}
EOF_C
for m in on:0 off:3; do
  name=${m%:*}
  if ! "$CLANG" -O1 -Wno-override-module -o "$WORK_DIR/run" "$WORK_DIR/$name.ll" \
    "$WORK_DIR/driver.c" 2> "$WORK_DIR/cc.log"; then
    cat "$WORK_DIR/cc.log" >&2
    fail "run $name: does not compile"
  fi
  rc=0
  "$WORK_DIR/run" "${m#*:}" || rc=$?
  [ $rc = 0 ] || fail "run $name: check $rc"
done
echo "PASS: run"

echo "ALL PASS"

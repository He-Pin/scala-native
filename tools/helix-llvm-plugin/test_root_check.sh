#!/usr/bin/env sh
# SPDX-License-Identifier: Apache-2.0
#
# Copyright 2026 Scala Native Contributors
#
# The independent check of the statepoint rewrite (HelixRootCheck.h): first
# that it reports addresses that a statepoint left behind, in functions that
# are written that way, then that the rewrite leaves none behind.
set -eu

SCRIPT_DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
LLVM_BIN="${LLVM_BIN:-/usr/lib/llvm-16/bin}"
LLVM_MAJOR="${LLVM_MAJOR:-16}"
OPT="$LLVM_BIN/opt"

if [ ! -x "$OPT" ]; then
  echo "error: $OPT not found" >&2
  exit 1
fi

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

# Runs the plugin over case `name` and keeps the reports.
run_case() {
  HELIX_SP_VERIFY=1 "$OPT" -load-pass-plugin="$PLUGIN" -passes='default<O0>' \
    -S "$WORK_DIR/$1.ll" -o "$WORK_DIR/$1.out.ll" 2> "$WORK_DIR/$1.err" ||
    { cat "$WORK_DIR/$1.err" >&2; fail "$1: opt failed"; }
  "$OPT" -passes=verify -disable-output "$WORK_DIR/$1.out.ll"
  grep -q 'ROOT CHECK\] module=' "$WORK_DIR/$1.err" || fail "$1: no check ran"
}

# The kinds that were reported for function `fn` of case `name`.
kinds_of() {
  sed -n "s/.*ROOT CHECK\] fn=$2 kind=//p" "$WORK_DIR/$1.err" |
    sort -u | tr '\n' ' ' | sed 's/ $//'
}

expect_kinds() {
  got=$(kinds_of "$1" "$2")
  [ "$got" = "$3" ] || fail "$1: $2 reported [$got], expected [$3]"
}

# ---------------------------------------------------------------------------
# Statepoints that are written by hand, right and wrong.
# ---------------------------------------------------------------------------
cat > "$WORK_DIR/by_hand.ll" << 'EOF'
target triple = "x86_64-pc-linux-gnu"

%state = type { i8, i8, i64, i64 }
@scalanative_GC_helix_state = external global %state
@static = external global i64

declare void @stop()
declare i1 @more()
declare void @use(ptr)
declare token @llvm.experimental.gc.statepoint.p0(i64 immarg, i32 immarg, ptr, i32 immarg, i32 immarg, ...)
declare ptr addrspace(1) @llvm.experimental.gc.relocate.p1(token, i32 immarg, i32 immarg)

define i64 @ref_kept(ptr addrspace(1) %o) gc "statepoint-example" {
  %t = call token (i64, i32, ptr, i32, i32, ...) @llvm.experimental.gc.statepoint.p0(i64 0, i32 0, ptr elementtype(void ()) @stop, i32 0, i32 0, i32 0, i32 0) [ "gc-live"(ptr addrspace(1) %o) ]
  %r = call ptr addrspace(1) @llvm.experimental.gc.relocate.p1(token %t, i32 0, i32 0)
  %v = load i64, ptr addrspace(1) %r
  ret i64 %v
}

define i64 @ref_left(ptr addrspace(1) %o) gc "statepoint-example" {
  %t = call token (i64, i32, ptr, i32, i32, ...) @llvm.experimental.gc.statepoint.p0(i64 0, i32 0, ptr elementtype(void ()) @stop, i32 0, i32 0, i32 0, i32 0) [ "gc-live"(ptr addrspace(1) %o) ]
  %r = call ptr addrspace(1) @llvm.experimental.gc.relocate.p1(token %t, i32 0, i32 0)
  %v = load i64, ptr addrspace(1) %o
  ret i64 %v
}

; Around the loop only: the first read is right.
define i64 @ref_left_in_loop(ptr addrspace(1) %o) gc "statepoint-example" {
entry:
  br label %loop
loop:
  %v = load i64, ptr addrspace(1) %o
  %t = call token (i64, i32, ptr, i32, i32, ...) @llvm.experimental.gc.statepoint.p0(i64 0, i32 0, ptr elementtype(void ()) @stop, i32 0, i32 0, i32 0, i32 0)
  %c = icmp eq i64 %v, 0
  br i1 %c, label %loop, label %done
done:
  ret i64 %v
}

define i64 @raw_left(ptr addrspace(1) %o) gc "statepoint-example" {
  %f = getelementptr i8, ptr addrspace(1) %o, i64 8
  %raw = addrspacecast ptr addrspace(1) %f to ptr
  %t = call token (i64, i32, ptr, i32, i32, ...) @llvm.experimental.gc.statepoint.p0(i64 0, i32 0, ptr elementtype(void ()) @stop, i32 0, i32 0, i32 0, i32 0)
  %v = load i64, ptr %raw
  ret i64 %v
}

define i64 @raw_pinned(ptr addrspace(1) %o) gc "statepoint-example" {
  %f = getelementptr i8, ptr addrspace(1) %o, i64 8
  %raw = addrspacecast ptr addrspace(1) %f to ptr
  %pin = getelementptr i8, ptr addrspace(1) %o, i64 1
  %t = call token (i64, i32, ptr, i32, i32, ...) @llvm.experimental.gc.statepoint.p0(i64 0, i32 0, ptr elementtype(void (ptr)) @use, i32 1, i32 0, ptr %raw, i32 0, i32 0) [ "gc-live"(ptr addrspace(1) %pin) ]
  %p = call ptr addrspace(1) @llvm.experimental.gc.relocate.p1(token %t, i32 0, i32 0) "helix-pin-relocation"
  %v = load i64, ptr %raw
  ret i64 %v
}

; Read from memory as a plain pointer, which is what the pin holds: the one name
; of the object is as good after the statepoint as the other.
define i64 @plain_pinned(ptr %slot, ptr %other) gc "statepoint-example" {
  %raw = load ptr, ptr %slot
  %o = addrspacecast ptr %raw to ptr addrspace(1)
  %b = load ptr, ptr %other
  %i = ptrtoint ptr %raw to i64
  %m = or i64 %i, 1
  %pin = inttoptr i64 %m to ptr addrspace(1)
  %t = call token (i64, i32, ptr, i32, i32, ...) @llvm.experimental.gc.statepoint.p0(i64 0, i32 0, ptr elementtype(void ()) @stop, i32 0, i32 0, i32 0, i32 0) [ "gc-live"(ptr addrspace(1) %pin) ]
  %p = call ptr addrspace(1) @llvm.experimental.gc.relocate.p1(token %t, i32 0, i32 0) "helix-pin-relocation"
  %v = load i64, ptr addrspace(1) %o
  ret i64 %v
}

define i64 @plain_other_pinned(ptr %slot, ptr %other) gc "statepoint-example" {
  %raw = load ptr, ptr %slot
  %o = addrspacecast ptr %raw to ptr addrspace(1)
  %b = load ptr, ptr %other
  %i = ptrtoint ptr %b to i64
  %m = or i64 %i, 1
  %pin = inttoptr i64 %m to ptr addrspace(1)
  %t = call token (i64, i32, ptr, i32, i32, ...) @llvm.experimental.gc.statepoint.p0(i64 0, i32 0, ptr elementtype(void ()) @stop, i32 0, i32 0, i32 0, i32 0) [ "gc-live"(ptr addrspace(1) %pin) ]
  %p = call ptr addrspace(1) @llvm.experimental.gc.relocate.p1(token %t, i32 0, i32 0) "helix-pin-relocation"
  %v = load i64, ptr addrspace(1) %o
  ret i64 %v
}

; An address as an integer: to compare it is no read, to load from it is one.
define i64 @int_left(ptr addrspace(1) %o) gc "statepoint-example" {
  %i = ptrtoint ptr addrspace(1) %o to i64
  %t = call token (i64, i32, ptr, i32, i32, ...) @llvm.experimental.gc.statepoint.p0(i64 0, i32 0, ptr elementtype(void ()) @stop, i32 0, i32 0, i32 0, i32 0)
  %i8 = add i64 %i, 8
  %p = inttoptr i64 %i8 to ptr
  %v = load i64, ptr %p
  ret i64 %v
}

define i1 @int_compared(ptr addrspace(1) %o, i64 %other) gc "statepoint-example" {
  %i = ptrtoint ptr addrspace(1) %o to i64
  %t = call token (i64, i32, ptr, i32, i32, ...) @llvm.experimental.gc.statepoint.p0(i64 0, i32 0, ptr elementtype(void ()) @stop, i32 0, i32 0, i32 0, i32 0)
  %c = icmp eq i64 %i, %other
  ret i1 %c
}

; Read before the statepoint and decoded after it.
define i64 @decode_left(ptr %slot) gc "statepoint-example" {
  %base = load i64, ptr getelementptr (%state, ptr @scalanative_GC_helix_state, i64 0, i32 2)
  %n = load i32, ptr %slot
  %t = call token (i64, i32, ptr, i32, i32, ...) @llvm.experimental.gc.statepoint.p0(i64 0, i32 0, ptr elementtype(void ()) @stop, i32 0, i32 0, i32 0, i32 0)
  %w = zext i32 %n to i64
  %s = shl i64 %w, 3
  %a = add i64 %base, %s
  %p = inttoptr i64 %a to ptr
  %v = load i64, ptr %p
  ret i64 %v
}

; The same with zero-based references, whose address is only shifted.
define i64 @decode_zero_left(ptr %slot) gc "statepoint-example" {
  %n = load i32, ptr %slot
  %t = call token (i64, i32, ptr, i32, i32, ...) @llvm.experimental.gc.statepoint.p0(i64 0, i32 0, ptr elementtype(void ()) @stop, i32 0, i32 0, i32 0, i32 0)
  %w = zext i32 %n to i64
  %s = shl i64 %w, 3
  %p = inttoptr i64 %s to ptr
  %v = load i64, ptr %p
  ret i64 %v
}

define i64 @decode_zero_merged(ptr %slot, i1 %c, i64 %plain) gc "statepoint-example" {
  %n = load i32, ptr %slot
  %t = call token (i64, i32, ptr, i32, i32, ...) @llvm.experimental.gc.statepoint.p0(i64 0, i32 0, ptr elementtype(void ()) @stop, i32 0, i32 0, i32 0, i32 0)
  br i1 %c, label %yes, label %done
yes:
  %w = zext i32 %n to i64
  %s = shl i64 %w, 3
  br label %done
done:
  %a = phi i64 [ %plain, %0 ], [ %s, %yes ]
  %p = inttoptr i64 %a to ptr
  %v = load i64, ptr %p
  ret i64 %v
}

define void @encode_zero_left(ptr addrspace(1) %o, ptr %slot) gc "statepoint-example" {
  %i = ptrtoint ptr addrspace(1) %o to i64
  %s = lshr i64 %i, 3
  %n = trunc i64 %s to i32
  %t = call token (i64, i32, ptr, i32, i32, ...) @llvm.experimental.gc.statepoint.p0(i64 0, i32 0, ptr elementtype(void ()) @stop, i32 0, i32 0, i32 0, i32 0)
  store i32 %n, ptr %slot
  ret void
}

; Encoded before the statepoint and stored after it.
define void @encode_left(ptr addrspace(1) %o, ptr %slot) gc "statepoint-example" {
  %base = load i64, ptr getelementptr (%state, ptr @scalanative_GC_helix_state, i64 0, i32 2)
  %i = ptrtoint ptr addrspace(1) %o to i64
  %d = sub i64 %i, %base
  %s = lshr i64 %d, 3
  %n = trunc i64 %s to i32
  %t = call token (i64, i32, ptr, i32, i32, ...) @llvm.experimental.gc.statepoint.p0(i64 0, i32 0, ptr elementtype(void ()) @stop, i32 0, i32 0, i32 0, i32 0)
  store i32 %n, ptr %slot
  ret void
}

; A static object does not move, and an index is no reference.
define void @encode_static(ptr %slot, i32 %index, ptr %plain) gc "statepoint-example" {
  %base = load i64, ptr getelementptr (%state, ptr @scalanative_GC_helix_state, i64 0, i32 2)
  %d = sub i64 ptrtoint (ptr @static to i64), %base
  %s = lshr i64 %d, 3
  %n = trunc i64 %s to i32
  %t = call token (i64, i32, ptr, i32, i32, ...) @llvm.experimental.gc.statepoint.p0(i64 0, i32 0, ptr elementtype(void ()) @stop, i32 0, i32 0, i32 0, i32 0)
  store i32 %n, ptr %slot
  %w = zext i32 %index to i64
  %q = getelementptr i64, ptr %plain, i64 %w
  store i64 0, ptr %q
  ret void
}

; The pin holds %b where %c is true, but the address is one of %a.
define i64 @raw_half_pinned(i1 %c, ptr addrspace(1) %a, ptr addrspace(1) %b) gc "statepoint-example" {
  %raw = addrspacecast ptr addrspace(1) %a to ptr
  %o = select i1 %c, ptr addrspace(1) %b, ptr addrspace(1) %a
  %pin = getelementptr i8, ptr addrspace(1) %o, i64 1
  %t = call token (i64, i32, ptr, i32, i32, ...) @llvm.experimental.gc.statepoint.p0(i64 0, i32 0, ptr elementtype(void ()) @stop, i32 0, i32 0, i32 0, i32 0) [ "gc-live"(ptr addrspace(1) %pin) ]
  %p = call ptr addrspace(1) @llvm.experimental.gc.relocate.p1(token %t, i32 0, i32 0) "helix-pin-relocation"
  %v = load i64, ptr %raw
  ret i64 %v
}

; Here the address is one of the pinned object either way.
define i64 @raw_merge_pinned(i1 %c, ptr addrspace(1) %a, ptr addrspace(1) %b) gc "statepoint-example" {
  %ra = addrspacecast ptr addrspace(1) %a to ptr
  %fb = getelementptr i8, ptr addrspace(1) %b, i64 8
  %rb = addrspacecast ptr addrspace(1) %fb to ptr
  %raw = select i1 %c, ptr %rb, ptr %ra
  %o = select i1 %c, ptr addrspace(1) %b, ptr addrspace(1) %a
  %pin = getelementptr i8, ptr addrspace(1) %o, i64 1
  %t = call token (i64, i32, ptr, i32, i32, ...) @llvm.experimental.gc.statepoint.p0(i64 0, i32 0, ptr elementtype(void ()) @stop, i32 0, i32 0, i32 0, i32 0) [ "gc-live"(ptr addrspace(1) %pin) ]
  %p = call ptr addrspace(1) @llvm.experimental.gc.relocate.p1(token %t, i32 0, i32 0) "helix-pin-relocation"
  %v = load i64, ptr %raw
  ret i64 %v
}

; Relocated with the base of another object, and as a base of its own.
define i64 @base_of_other(ptr addrspace(1) %a, ptr addrspace(1) %b) gc "statepoint-example" {
  %f = getelementptr i8, ptr addrspace(1) %a, i64 16
  %t = call token (i64, i32, ptr, i32, i32, ...) @llvm.experimental.gc.statepoint.p0(i64 0, i32 0, ptr elementtype(void ()) @stop, i32 0, i32 0, i32 0, i32 0) [ "gc-live"(ptr addrspace(1) %f, ptr addrspace(1) %b) ]
  %p = call ptr addrspace(1) @llvm.experimental.gc.relocate.p1(token %t, i32 1, i32 0)
  %v = load i64, ptr addrspace(1) %p
  ret i64 %v
}

define i64 @base_is_field(ptr addrspace(1) %a) gc "statepoint-example" {
  %f = getelementptr i8, ptr addrspace(1) %a, i64 16
  %t = call token (i64, i32, ptr, i32, i32, ...) @llvm.experimental.gc.statepoint.p0(i64 0, i32 0, ptr elementtype(void ()) @stop, i32 0, i32 0, i32 0, i32 0) [ "gc-live"(ptr addrspace(1) %f) ]
  %p = call ptr addrspace(1) @llvm.experimental.gc.relocate.p1(token %t, i32 0, i32 0)
  %v = load i64, ptr addrspace(1) %p
  ret i64 %v
}

define i64 @base_is_static_field(i1 %c, ptr addrspace(1) %a, i64 %n) gc "statepoint-example" {
  %f = getelementptr i64, ptr @static, i64 %n
  %s = addrspacecast ptr %f to ptr addrspace(1)
  %o = select i1 %c, ptr addrspace(1) %a, ptr addrspace(1) %s
  %t = call token (i64, i32, ptr, i32, i32, ...) @llvm.experimental.gc.statepoint.p0(i64 0, i32 0, ptr elementtype(void ()) @stop, i32 0, i32 0, i32 0, i32 0) [ "gc-live"(ptr addrspace(1) %o) ]
  %p = call ptr addrspace(1) @llvm.experimental.gc.relocate.p1(token %t, i32 0, i32 0)
  %v = load i64, ptr addrspace(1) %p
  ret i64 %v
}

; An object that is found from a word of memory, as from the lock word that
; points at it, is no field of another object.
define i64 @base_from_word(ptr %slot) gc "statepoint-example" {
  %w = load i64, ptr %slot
  %m = and i64 %w, -8
  %lock = inttoptr i64 %m to ptr
  %start = getelementptr i8, ptr %lock, i64 -16
  %o = addrspacecast ptr %start to ptr addrspace(1)
  %t = call token (i64, i32, ptr, i32, i32, ...) @llvm.experimental.gc.statepoint.p0(i64 0, i32 0, ptr elementtype(void ()) @stop, i32 0, i32 0, i32 0, i32 0) [ "gc-live"(ptr addrspace(1) %o) ]
  %p = call ptr addrspace(1) @llvm.experimental.gc.relocate.p1(token %t, i32 0, i32 0)
  %v = load i64, ptr addrspace(1) %p
  ret i64 %v
}

define ptr addrspace(1) @struct_left(ptr %slot, ptr addrspace(1) %a, ptr addrspace(1) %b) gc "statepoint-example" {
  %r = cmpxchg ptr %slot, ptr addrspace(1) %a, ptr addrspace(1) %b seq_cst seq_cst
  %t = call token (i64, i32, ptr, i32, i32, ...) @llvm.experimental.gc.statepoint.p0(i64 0, i32 0, ptr elementtype(void ()) @stop, i32 0, i32 0, i32 0, i32 0)
  %o = extractvalue { ptr addrspace(1), i1 } %r, 0
  ret ptr addrspace(1) %o
}

; Two compressed references, one from before the statepoint.
define i1 @compared_left(ptr %slot, ptr %other) gc "statepoint-example" {
  %base = load i64, ptr getelementptr (%state, ptr @scalanative_GC_helix_state, i64 0, i32 2)
  %n = load i32, ptr %slot
  %w = zext i32 %n to i64
  %s = shl i64 %w, 3
  %a = add i64 %base, %s
  %p = inttoptr i64 %a to ptr
  store i64 0, ptr %p
  %t = call token (i64, i32, ptr, i32, i32, ...) @llvm.experimental.gc.statepoint.p0(i64 0, i32 0, ptr elementtype(void ()) @stop, i32 0, i32 0, i32 0, i32 0)
  %m = load i32, ptr %other
  %c = icmp eq i32 %n, %m
  ret i1 %c
}

; Both objects are known to the base, but on the wrong sides.
define i64 @base_swapped(i1 %c, ptr addrspace(1) %a, ptr addrspace(1) %b) gc "statepoint-example" {
  %fa = getelementptr i8, ptr addrspace(1) %a, i64 8
  %fb = getelementptr i8, ptr addrspace(1) %b, i64 8
  %f = select i1 %c, ptr addrspace(1) %fa, ptr addrspace(1) %fb
  %o = select i1 %c, ptr addrspace(1) %b, ptr addrspace(1) %a
  %t = call token (i64, i32, ptr, i32, i32, ...) @llvm.experimental.gc.statepoint.p0(i64 0, i32 0, ptr elementtype(void ()) @stop, i32 0, i32 0, i32 0, i32 0) [ "gc-live"(ptr addrspace(1) %f, ptr addrspace(1) %o) ]
  %p = call ptr addrspace(1) @llvm.experimental.gc.relocate.p1(token %t, i32 1, i32 0)
  %v = load i64, ptr addrspace(1) %p
  ret i64 %v
}

; An address from before the statepoint is no match for one from after it.
; The sum of a decoded reference, whose base is null where the reference is. The
; second one asks about another reference.
define i64 @base_unless_null(ptr %slot, ptr %other) gc "statepoint-example" {
  %base = load i64, ptr getelementptr (%state, ptr @scalanative_GC_helix_state, i64 0, i32 2)
  %static = load i64, ptr getelementptr (%state, ptr @scalanative_GC_helix_state, i64 0, i32 3)
  %e = load atomic i32, ptr %slot unordered, align 4
  %f = load atomic i32, ptr %other unordered, align 4
  %high = icmp uge i32 %e, -134217728
  %mask = sext i1 %high to i64
  %both = xor i64 %base, %static
  %flip = and i64 %both, %mask
  %from = xor i64 %base, %flip
  %w = zext i32 %e to i64
  %s = shl i64 %w, 3
  %a = add i64 %from, %s
  %p = inttoptr i64 %a to ptr
  %r = addrspacecast ptr %p to ptr addrspace(1)
  %null = icmp eq i32 %e, 0
  %object = select i1 %null, ptr addrspace(1) null, ptr addrspace(1) %r
  %t = call token (i64, i32, ptr, i32, i32, ...) @llvm.experimental.gc.statepoint.p0(i64 0, i32 0, ptr elementtype(void ()) @stop, i32 0, i32 0, i32 0, i32 0) [ "gc-live"(ptr addrspace(1) %object, ptr addrspace(1) %r) ]
  %n = call ptr addrspace(1) @llvm.experimental.gc.relocate.p1(token %t, i32 0, i32 1)
  %v = load i64, ptr addrspace(1) %n
  ret i64 %v
}

define i64 @base_unless_other_null(ptr %slot, ptr %other) gc "statepoint-example" {
  %base = load i64, ptr getelementptr (%state, ptr @scalanative_GC_helix_state, i64 0, i32 2)
  %static = load i64, ptr getelementptr (%state, ptr @scalanative_GC_helix_state, i64 0, i32 3)
  %e = load atomic i32, ptr %slot unordered, align 4
  %f = load atomic i32, ptr %other unordered, align 4
  %high = icmp uge i32 %e, -134217728
  %mask = sext i1 %high to i64
  %both = xor i64 %base, %static
  %flip = and i64 %both, %mask
  %from = xor i64 %base, %flip
  %w = zext i32 %e to i64
  %s = shl i64 %w, 3
  %a = add i64 %from, %s
  %p = inttoptr i64 %a to ptr
  %r = addrspacecast ptr %p to ptr addrspace(1)
  %null = icmp eq i32 %f, 0
  %object = select i1 %null, ptr addrspace(1) null, ptr addrspace(1) %r
  %t = call token (i64, i32, ptr, i32, i32, ...) @llvm.experimental.gc.statepoint.p0(i64 0, i32 0, ptr elementtype(void ()) @stop, i32 0, i32 0, i32 0, i32 0) [ "gc-live"(ptr addrspace(1) %object, ptr addrspace(1) %r) ]
  %n = call ptr addrspace(1) @llvm.experimental.gc.relocate.p1(token %t, i32 0, i32 1)
  %v = load i64, ptr addrspace(1) %n
  ret i64 %v
}

define i1 @int_old_and_new(ptr addrspace(1) %o) gc "statepoint-example" {
  %i = ptrtoint ptr addrspace(1) %o to i64
  %t = call token (i64, i32, ptr, i32, i32, ...) @llvm.experimental.gc.statepoint.p0(i64 0, i32 0, ptr elementtype(void ()) @stop, i32 0, i32 0, i32 0, i32 0) [ "gc-live"(ptr addrspace(1) %o) ]
  %r = call ptr addrspace(1) @llvm.experimental.gc.relocate.p1(token %t, i32 0, i32 0)
  %n = ptrtoint ptr addrspace(1) %r to i64
  %c = icmp eq i64 %i, %n
  ret i1 %c
}

; Each call pins the object by the name that the call before gave it.
define void @raw_pinned_in_loop(ptr addrspace(1) %o) gc "statepoint-example" {
entry:
  %raw = addrspacecast ptr addrspace(1) %o to ptr
  br label %loop
loop:
  %l = phi ptr addrspace(1) [ %o, %entry ], [ %r, %loop ]
  %pin = getelementptr i8, ptr addrspace(1) %l, i64 1
  %t = call token (i64, i32, ptr, i32, i32, ...) @llvm.experimental.gc.statepoint.p0(i64 0, i32 0, ptr elementtype(void (ptr)) @use, i32 1, i32 0, ptr %raw, i32 0, i32 0) [ "gc-live"(ptr addrspace(1) %l, ptr addrspace(1) %pin) ]
  %r = call ptr addrspace(1) @llvm.experimental.gc.relocate.p1(token %t, i32 0, i32 0)
  %p = call ptr addrspace(1) @llvm.experimental.gc.relocate.p1(token %t, i32 1, i32 1) "helix-pin-relocation"
  %m = call i1 @more() "gc-leaf-function"
  br i1 %m, label %loop, label %done
done:
  ret void
}
EOF
run_case by_hand
expect_kinds by_hand ref_kept ""
expect_kinds by_hand ref_left ref
expect_kinds by_hand ref_left_in_loop ref
expect_kinds by_hand raw_left raw
expect_kinds by_hand raw_pinned ""
expect_kinds by_hand plain_pinned ""
expect_kinds by_hand plain_other_pinned ref
expect_kinds by_hand int_left raw
expect_kinds by_hand int_compared ""
expect_kinds by_hand decode_left i32
expect_kinds by_hand decode_zero_left i32
expect_kinds by_hand decode_zero_merged i32
expect_kinds by_hand encode_zero_left i32
expect_kinds by_hand encode_left i32
expect_kinds by_hand encode_static ""
expect_kinds by_hand raw_half_pinned raw
expect_kinds by_hand raw_merge_pinned ""
expect_kinds by_hand base_of_other base
expect_kinds by_hand base_is_field base
expect_kinds by_hand base_is_static_field ""
expect_kinds by_hand base_from_word ""
expect_kinds by_hand struct_left ref
expect_kinds by_hand compared_left i32
expect_kinds by_hand base_swapped base
expect_kinds by_hand base_unless_null ""
expect_kinds by_hand base_unless_other_null base
expect_kinds by_hand int_old_and_new raw
expect_kinds by_hand raw_pinned_in_loop ""
echo "PASS: by_hand"

# ---------------------------------------------------------------------------
# The bases of two PHI nodes that read each other. The base of the inner one is
# read by the base of the outer one alone, across the statepoint of the back
# edge, and has to be relocated there like every other reference.
# ---------------------------------------------------------------------------
cat > "$WORK_DIR/base_of_base.ll" << 'EOF'
target triple = "x86_64-pc-linux-gnu"

declare void @stop()
declare i1 @more()
declare i1 @which()

define ptr addrspace(1) @nested(ptr addrspace(1) %a, ptr addrspace(1) %b) gc "statepoint-example" {
entry:
  %first = getelementptr i8, ptr addrspace(1) %a, i64 16
  br label %head
head:
  %outer = phi ptr addrspace(1) [ %first, %entry ], [ %inner, %latch ]
  %w = call i1 @which()
  br i1 %w, label %other, label %latch
other:
  %second = getelementptr i8, ptr addrspace(1) %b, i64 24
  br label %latch
latch:
  %inner = phi ptr addrspace(1) [ %outer, %head ], [ %second, %other ]
  call void @stop()
  %m = call i1 @more()
  br i1 %m, label %head, label %done
done:
  ret ptr addrspace(1) %inner
}

define ptr addrspace(1) @nested_select(ptr addrspace(1) %a, ptr addrspace(1) %b) gc "statepoint-example" {
entry:
  %first = getelementptr i8, ptr addrspace(1) %a, i64 16
  br label %head
head:
  %outer = phi ptr addrspace(1) [ %first, %entry ], [ %inner, %head ]
  %w = call i1 @which()
  %second = getelementptr i8, ptr addrspace(1) %b, i64 24
  %inner = select i1 %w, ptr addrspace(1) %outer, ptr addrspace(1) %second
  call void @stop()
  %m = call i1 @more()
  br i1 %m, label %head, label %done
done:
  ret ptr addrspace(1) %inner
}

; These read each other as well, but all of them are objects: no base of their
; own is needed, and none may be left in the code.
define ptr addrspace(1) @nested_objects(ptr addrspace(1) %a, ptr addrspace(1) %b) gc "statepoint-example" {
entry:
  %field = getelementptr i8, ptr addrspace(1) %a, i64 16
  br label %head
head:
  %outer = phi ptr addrspace(1) [ %a, %entry ], [ %inner, %latch ]
  %derived = phi ptr addrspace(1) [ %field, %entry ], [ %next, %latch ]
  %w = call i1 @which()
  br i1 %w, label %other, label %latch
other:
  br label %latch
latch:
  %inner = phi ptr addrspace(1) [ %outer, %head ], [ %b, %other ]
  %next = getelementptr i8, ptr addrspace(1) %inner, i64 8
  call void @stop()
  %m = call i1 @more()
  br i1 %m, label %head, label %done
done:
  ret ptr addrspace(1) %derived
}

; A frozen address points into the same object.
define ptr addrspace(1) @frozen(ptr addrspace(1) %a) gc "statepoint-example" {
  %field = getelementptr i8, ptr addrspace(1) %a, i64 16
  %f = freeze ptr addrspace(1) %field
  call void @stop()
  ret ptr addrspace(1) %f
}
EOF
run_case base_of_base
for fn in nested nested_select nested_objects frozen; do
  expect_kinds base_of_base "$fn" ""
done
# One base for each PHI node and select, not one for every value asked about.
bases_of() {
  sed -n "/^define .*@$1(/,/^}/p" "$WORK_DIR/base_of_base.out.ll" |
    grep -cE "^  %$2\.base[0-9]* = (phi|select)" || true
}
for value in outer inner; do
  [ "$(bases_of nested $value)" = 1 ] || fail "base_of_base: bases of %$value"
  [ "$(bases_of nested_objects $value)" = 0 ] ||
    fail "base_of_base: %$value is an object and has a base"
done
[ "$(bases_of nested_objects derived)" = 1 ] ||
  fail "base_of_base: base of %derived"
echo "PASS: base_of_base"

# ---------------------------------------------------------------------------
# A loop where the walk for the base of `%i` comes back to `%n`, a field of
# `%j`, before it has seen `%j`. The base of `%j` is one of its own then too,
# never `%n` or `%j`: those are moved by the distance of the wrong object.
# ---------------------------------------------------------------------------
cat > "$WORK_DIR/field_first.ll" << 'EOF'
target triple = "x86_64-pc-linux-gnu"

declare i1 @more()
declare void @stop()
declare void @sink(ptr addrspace(1))
declare void @use(ptr)

define ptr addrspace(1) @field_first(ptr addrspace(1) %a, ptr addrspace(1) %b) gc "statepoint-example" {
entry:
  br label %loop
loop:
  %i = phi ptr addrspace(1) [ %b, %entry ], [ %n, %loop ]
  %j = phi ptr addrspace(1) [ %a, %entry ], [ %n, %loop ]
  %n = getelementptr i8, ptr addrspace(1) %j, i64 8
  call void @sink(ptr addrspace(1) %i)
  call void @sink(ptr addrspace(1) %j)
  %m = call i1 @more()
  br i1 %m, label %loop, label %done
done:
  ret ptr addrspace(1) %i
}

; Several calls with plain pointers of merged objects: the order in which the
; plugin looks at them may not depend on where they are in memory.
define void @many_pins(ptr addrspace(1) %a, ptr addrspace(1) %b) gc "statepoint-example" {
entry:
  br label %loop
loop:
  %i = phi ptr addrspace(1) [ %b, %entry ], [ %n, %loop ]
  %j = phi ptr addrspace(1) [ %a, %entry ], [ %k, %loop ]
  %n = getelementptr i8, ptr addrspace(1) %j, i64 8
  %m1 = call i1 @more()
  %k = select i1 %m1, ptr addrspace(1) %i, ptr addrspace(1) %n
  %r1 = addrspacecast ptr addrspace(1) %i to ptr
  call void @use(ptr %r1)
  %r2 = addrspacecast ptr addrspace(1) %j to ptr
  call void @use(ptr %r2)
  %r3 = addrspacecast ptr addrspace(1) %k to ptr
  call void @use(ptr %r3)
  %r4 = addrspacecast ptr addrspace(1) %n to ptr
  call void @use(ptr %r4)
  %m = call i1 @more()
  br i1 %m, label %loop, label %done
done:
  ret void
}
EOF
run_case field_first
expect_kinds field_first field_first ""
expect_kinds field_first many_pins ""
cp "$WORK_DIR/field_first.out.ll" "$WORK_DIR/first.out.ll"
for round in 1 2 3 4 5 6 7 8; do
  run_case field_first
  cmp -s "$WORK_DIR/first.out.ll" "$WORK_DIR/field_first.out.ll" ||
    fail "field_first: round $round made other code"
done
echo "PASS: field_first"

# ---------------------------------------------------------------------------
# A handler that ends in a call which unwinds to the same handler.
# ---------------------------------------------------------------------------
cat > "$WORK_DIR/handler_loop.ll" << 'EOF'
target triple = "x86_64-pc-linux-gnu"

declare void @stop()
declare i32 @personality(...)

define ptr addrspace(1) @handler_loop(ptr addrspace(1) %a) gc "statepoint-example" personality ptr @personality {
entry:
  %first = getelementptr i8, ptr addrspace(1) %a, i64 8
  invoke void @stop() to label %done unwind label %handler
handler:
  %o = phi ptr addrspace(1) [ %first, %entry ], [ %next, %handler ]
  %x = landingpad { ptr, i32 } cleanup
  %next = getelementptr i8, ptr addrspace(1) %o, i64 8
  invoke void @stop() to label %done unwind label %handler
done:
  %r = phi ptr addrspace(1) [ %first, %entry ], [ %next, %handler ]
  ret ptr addrspace(1) %r
}
EOF
run_case handler_loop
expect_kinds handler_loop handler_loop ""
grep -q '^handler.lpbody:' "$WORK_DIR/handler_loop.out.ll" ||
  fail "handler_loop: the landing pad was not split"
echo "PASS: handler_loop"

# ---------------------------------------------------------------------------
# A compressed reference that only static objects can be behind stays valid
# after a safepoint. A read barrier is no safepoint, also when its call has
# another type than its declaration.
# ---------------------------------------------------------------------------
cat > "$WORK_DIR/fixed.ll" << 'EOF'
target triple = "x86_64-pc-linux-gnu"

declare void @stop()
declare void @use(ptr addrspace(1))
declare ptr @scalanative_GC_helix_load_barrier(ptr, ptr)

define linkonce_odr hidden ptr addrspace(1) @scalanative_GC_helix_late_decode_static(i32 %e) #0 {
  %w = zext i32 %e to i64
  %s = shl nuw nsw i64 %w, 3
  %p = inttoptr i64 %s to ptr addrspace(1)
  ret ptr addrspace(1) %p
}

define linkonce_odr hidden ptr addrspace(1) @scalanative_GC_helix_late_decode_heap(i32 %e) #0 {
  %w = zext i32 %e to i64
  %s = shl nuw nsw i64 %w, 3
  %p = inttoptr i64 %s to ptr addrspace(1)
  ret ptr addrspace(1) %p
}

define void @static_kept(ptr %from, ptr %to) gc "statepoint-example" {
  %e = load atomic i32, ptr %from unordered, align 4
  %p = call ptr addrspace(1) @scalanative_GC_helix_late_decode_static(i32 %e)
  call void @use(ptr addrspace(1) %p)
  store atomic i32 %e, ptr %to unordered, align 4
  ret void
}

define void @static_written_out(ptr %from, ptr %to) gc "statepoint-example" {
  %e = load atomic i32, ptr %from unordered, align 4
  %w = zext i32 %e to i64
  %s = shl i64 %w, 3
  %p = inttoptr i64 %s to ptr
  %r = addrspacecast ptr %p to ptr addrspace(1)
  call void @use(ptr addrspace(1) %r)
  store atomic i32 %e, ptr %to unordered, align 4
  ret void
}

define void @barrier_only(ptr %from, ptr %to) gc "statepoint-example" {
  %e = load atomic i32, ptr %from unordered, align 4
  %p = call ptr addrspace(1) @scalanative_GC_helix_late_decode_heap(i32 %e)
  %a = addrspacecast ptr addrspace(1) %p to ptr
  %n = call nonnull ptr addrspace(1) @scalanative_GC_helix_load_barrier(ptr %a, ptr %from)
  store ptr addrspace(1) %n, ptr %to
  ret void
}

attributes #0 = { noinline nounwind willreturn "helix-late-decode" }
EOF
run_case fixed
expect_kinds fixed static_kept ""
expect_kinds fixed static_written_out ""
sed -n '/@barrier_only/,/^}/p' "$WORK_DIR/fixed.out.ll" | grep -q statepoint.p0 &&
  fail "fixed: the read barrier became a statepoint"
echo "PASS: fixed"

echo "All root check tests passed."

#!/usr/bin/env sh
# SPDX-License-Identifier: Apache-2.0
#
# Copyright 2026 Scala Native Contributors
#
# Bounds checks of small loops: the pass moves them in front of the loop, and
# the program does the same as before for every range and array length: same
# result, same writes, same index in the exception.
#
# KEEP_WORK=<new directory> keeps the modules and the output.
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
trap '[ -n "${KEEP_WORK:-}" ] && cp -r "$WORK_DIR" "$KEEP_WORK"; rm -rf "$WORK_DIR"' EXIT

cat > "$WORK_DIR/loops.ll" << 'EOF'
target triple = "x86_64-pc-linux-gnu"

declare void @throw_oob(i32, i32) noreturn
declare void @scalanative_GC_yield()
declare i32 @__gxx_personality_v0(...)

; One array, a part of it.
define i64 @sum(ptr addrspace(1) %a, i32 %len, i32 %from, i32 %to) gc "statepoint-example" {
entry:
  %any = icmp slt i32 %from, %to
  br i1 %any, label %loop, label %exit
loop:
  %i = phi i32 [ %from, %entry ], [ %i.next, %latch ]
  %s = phi i64 [ 0, %entry ], [ %s.next, %latch ]
  %ok = icmp ult i32 %i, %len
  br i1 %ok, label %latch, label %oob
latch:
  %x = zext i32 %i to i64
  %p = getelementptr i32, ptr addrspace(1) %a, i64 %x
  %v = load i32, ptr addrspace(1) %p
  %w = sext i32 %v to i64
  %s.next = add i64 %s, %w
  %i.next = add nsw i32 %i, 1
  %more = icmp slt i32 %i.next, %to
  br i1 %more, label %loop, label %exit
oob:
  call void @throw_oob(i32 %i, i32 %len)
  unreachable
exit:
  %r = phi i64 [ 0, %entry ], [ %s.next, %latch ]
  ret i64 %r
}

; The same with a poll in the loop.
define i64 @sum_poll(ptr addrspace(1) %a, i32 %len, i32 %from, i32 %to) gc "statepoint-example" {
entry:
  %any = icmp slt i32 %from, %to
  br i1 %any, label %loop, label %exit
loop:
  %i = phi i32 [ %from, %entry ], [ %i.next, %latch ]
  %s = phi i64 [ 0, %entry ], [ %s.next, %latch ]
  %ok = icmp ult i32 %i, %len
  br i1 %ok, label %latch, label %oob
latch:
  %x = zext i32 %i to i64
  %p = getelementptr i32, ptr addrspace(1) %a, i64 %x
  %v = load i32, ptr addrspace(1) %p
  %w = sext i32 %v to i64
  %s.next = add i64 %s, %w
  %i.next = add nsw i32 %i, 1
  call void @scalanative_GC_yield()
  %more = icmp slt i32 %i.next, %to
  br i1 %more, label %loop, label %exit
oob:
  call void @throw_oob(i32 %i, i32 %len)
  unreachable
exit:
  %r = phi i64 [ 0, %entry ], [ %s.next, %latch ]
  ret i64 %r
}

; Two arrays, one of them written to: the writes before a throw stay.
; The checks compare for equality, as the compiler leaves them.
define i64 @copy(ptr addrspace(1) %a, i32 %alen, ptr addrspace(1) %b, i32 %blen, i32 %from, i32 %to, i32 %shift) gc "statepoint-example" {
entry:
  %any = icmp slt i32 %from, %to
  br i1 %any, label %loop, label %exit
loop:
  %i = phi i32 [ %from, %entry ], [ %i.next, %latch ]
  %ok1 = icmp ult i32 %i, %alen
  br i1 %ok1, label %second, label %oob1
second:
  %j = add i32 %i, %shift
  %ok2 = icmp ult i32 %j, %blen
  br i1 %ok2, label %latch, label %oob2
latch:
  %x = zext i32 %i to i64
  %p = getelementptr i32, ptr addrspace(1) %a, i64 %x
  %v = load i32, ptr addrspace(1) %p
  %y = zext i32 %j to i64
  %q = getelementptr i32, ptr addrspace(1) %b, i64 %y
  store i32 %v, ptr addrspace(1) %q
  %i.next = add nsw i32 %i, 1
  %more = icmp slt i32 %i.next, %to
  br i1 %more, label %loop, label %exit
oob1:
  call void @throw_oob(i32 %i, i32 %alen)
  unreachable
oob2:
  call void @throw_oob(i32 %j, i32 %blen)
  unreachable
exit:
  ret i64 1
}

; Left early when a value is found.
define i64 @find(ptr addrspace(1) %a, i32 %len, i32 %from, i32 %to, i32 %key) gc "statepoint-example" {
entry:
  %any = icmp slt i32 %from, %to
  br i1 %any, label %loop, label %miss
loop:
  %i = phi i32 [ %from, %entry ], [ %i.next, %latch ]
  %ok = icmp ult i32 %i, %len
  br i1 %ok, label %look, label %oob
look:
  %x = zext i32 %i to i64
  %p = getelementptr i32, ptr addrspace(1) %a, i64 %x
  %v = load i32, ptr addrspace(1) %p
  %hit = icmp eq i32 %v, %key
  br i1 %hit, label %found, label %latch
latch:
  %i.next = add nsw i32 %i, 1
  %more = icmp slt i32 %i.next, %to
  br i1 %more, label %loop, label %miss
oob:
  call void @throw_oob(i32 %i, i32 %len)
  unreachable
found:
  %f = sext i32 %i to i64
  ret i64 %f
miss:
  ret i64 -1
}

; Downwards.
define i64 @down(ptr addrspace(1) %a, i32 %len, i32 %from, i32 %to) gc "statepoint-example" {
entry:
  %any = icmp sgt i32 %to, %from
  br i1 %any, label %loop, label %exit
loop:
  %i = phi i32 [ %to, %entry ], [ %i.next, %latch ]
  %s = phi i64 [ 0, %entry ], [ %s.next, %latch ]
  %ok = icmp ult i32 %i, %len
  br i1 %ok, label %latch, label %oob
latch:
  %x = zext i32 %i to i64
  %p = getelementptr i32, ptr addrspace(1) %a, i64 %x
  %v = load i32, ptr addrspace(1) %p
  %w = sext i32 %v to i64
  %s.next = add i64 %s, %w
  %i.next = add nsw i32 %i, -1
  %more = icmp sgt i32 %i.next, %from
  br i1 %more, label %loop, label %exit
oob:
  call void @throw_oob(i32 %i, i32 %len)
  unreachable
exit:
  %r = phi i64 [ 0, %entry ], [ %s.next, %latch ]
  ret i64 %r
}

; Downwards in steps of three.
define i64 @down3(ptr addrspace(1) %a, i32 %len, i32 %from, i32 %to) gc "statepoint-example" {
entry:
  %low = icmp slt i32 %from, -100
  %end = select i1 %low, i32 -100, i32 %from
  %any = icmp sgt i32 %to, %end
  br i1 %any, label %loop, label %exit
loop:
  %i = phi i32 [ %to, %entry ], [ %i.next, %latch ]
  %s = phi i64 [ 0, %entry ], [ %s.next, %latch ]
  %ok = icmp ult i32 %i, %len
  br i1 %ok, label %latch, label %oob
latch:
  %x = zext i32 %i to i64
  %p = getelementptr i32, ptr addrspace(1) %a, i64 %x
  %v = load i32, ptr addrspace(1) %p
  %w = sext i32 %v to i64
  %s.next = add i64 %s, %w
  %i.next = add nsw i32 %i, -3
  %more = icmp sgt i32 %i.next, %end
  br i1 %more, label %loop, label %exit
oob:
  call void @throw_oob(i32 %i, i32 %len)
  unreachable
exit:
  %r = phi i64 [ 0, %entry ], [ %s.next, %latch ]
  ret i64 %r
}

; Only some iterations look at the second array: that check stays.
define i64 @some(ptr addrspace(1) %a, i32 %alen, ptr addrspace(1) %b, i32 %blen, i32 %from, i32 %to) gc "statepoint-example" {
entry:
  %any = icmp slt i32 %from, %to
  br i1 %any, label %loop, label %exit
loop:
  %i = phi i32 [ %from, %entry ], [ %i.next, %latch ]
  %s = phi i64 [ 0, %entry ], [ %s.next, %latch ]
  %ok1 = icmp ult i32 %i, %alen
  br i1 %ok1, label %look, label %oob1
look:
  %x = zext i32 %i to i64
  %p = getelementptr i32, ptr addrspace(1) %a, i64 %x
  %v = load i32, ptr addrspace(1) %p
  %w = sext i32 %v to i64
  %bit = and i32 %v, 4
  %odd = icmp eq i32 %bit, 0
  br i1 %odd, label %latch, label %second
second:
  %ok2 = icmp ult i32 %i, %blen
  br i1 %ok2, label %add, label %oob2
add:
  %q = getelementptr i32, ptr addrspace(1) %b, i64 %x
  %u = load i32, ptr addrspace(1) %q
  %t = sext i32 %u to i64
  br label %latch
latch:
  %m = phi i64 [ 0, %look ], [ %t, %add ]
  %s1 = add i64 %s, %w
  %s.next = add i64 %s1, %m
  %i.next = add nsw i32 %i, 1
  %more = icmp slt i32 %i.next, %to
  br i1 %more, label %loop, label %exit
oob1:
  call void @throw_oob(i32 %i, i32 %alen)
  unreachable
oob2:
  call void @throw_oob(i32 %i, i32 %blen)
  unreachable
exit:
  %r = phi i64 [ 0, %entry ], [ %s.next, %latch ]
  ret i64 %r
}

; The throw unwinds to a handler of the method itself, and a sum is needed
; there.
define i64 @caught(ptr addrspace(1) %a, i32 %len, i32 %from, i32 %to) gc "statepoint-example" personality ptr @__gxx_personality_v0 {
entry:
  %any = icmp slt i32 %from, %to
  br i1 %any, label %loop, label %exit
loop:
  %i = phi i32 [ %from, %entry ], [ %i.next, %latch ]
  %s = phi i64 [ 0, %entry ], [ %s.next, %latch ]
  %ok = icmp ult i32 %i, %len
  br i1 %ok, label %latch, label %oob
latch:
  %x = zext i32 %i to i64
  %p = getelementptr i32, ptr addrspace(1) %a, i64 %x
  %v = load i32, ptr addrspace(1) %p
  %w = sext i32 %v to i64
  %s.next = add i64 %s, %w
  %i.next = add nsw i32 %i, 1
  %more = icmp slt i32 %i.next, %to
  br i1 %more, label %loop, label %exit
oob:
  invoke void @throw_oob(i32 %i, i32 %len) to label %dead unwind label %pad
dead:
  unreachable
pad:
  %lp = landingpad { ptr, i32 } catch ptr null
  %neg = sub i64 -7, %s
  ret i64 %neg
exit:
  %r = phi i64 [ 0, %entry ], [ %s.next, %latch ]
  ret i64 %r
}

; Every iteration but the last is checked with the index of the next one.
define i64 @pairs(ptr addrspace(1) %a, i32 %len, i32 %from, i32 %to) gc "statepoint-example" {
entry:
  %any = icmp slt i32 %from, %to
  br i1 %any, label %loop, label %exit
loop:
  %i = phi i32 [ %from, %entry ], [ %i.next, %latch ]
  %s = phi i64 [ 0, %entry ], [ %s.next, %latch ]
  %ok1 = icmp ult i32 %i, %len
  br i1 %ok1, label %second, label %oob1
second:
  %i.next = add i32 %i, 1
  %ok2 = icmp ult i32 %i.next, %len
  br i1 %ok2, label %latch, label %oob2
latch:
  %x = zext i32 %i to i64
  %p = getelementptr i32, ptr addrspace(1) %a, i64 %x
  %v = load i32, ptr addrspace(1) %p
  %y = zext i32 %i.next to i64
  %q = getelementptr i32, ptr addrspace(1) %a, i64 %y
  %u = load i32, ptr addrspace(1) %q
  %d = xor i32 %u, %v
  %w = sext i32 %d to i64
  %s.next = add i64 %s, %w
  %more = icmp slt i32 %i.next, %to
  br i1 %more, label %loop, label %exit
oob1:
  call void @throw_oob(i32 %i, i32 %len)
  unreachable
oob2:
  call void @throw_oob(i32 %i.next, i32 %len)
  unreachable
exit:
  %r = phi i64 [ 0, %entry ], [ %s.next, %latch ]
  ret i64 %r
}

; The second loop ends at a value that the first one read last.
define i64 @twice(ptr addrspace(1) %a, i32 %len, ptr addrspace(1) %b, i32 %from, i32 %to, ptr addrspace(1) %cell) gc "statepoint-example" {
entry:
  %any = icmp slt i32 %from, %to
  br i1 %any, label %loop, label %exit
loop:
  %i = phi i32 [ %from, %entry ], [ %i.next, %latch ]
  %ok = icmp ult i32 %i, %len
  br i1 %ok, label %latch, label %oob
latch:
  %x = zext i32 %i to i64
  %q = getelementptr i32, ptr addrspace(1) %b, i64 %x
  store i32 %i, ptr addrspace(1) %q
  %n = load i32, ptr addrspace(1) %cell
  %n.low = and i32 %n, 63
  %n.more = add i32 %n.low, 1
  %i.next = add nsw i32 %i, 1
  %more = icmp slt i32 %i.next, %to
  br i1 %more, label %loop, label %between
between:
  %end = add i32 %n.more, 3
  br label %loop2
loop2:
  %j = phi i32 [ 0, %between ], [ %j.next, %latch2 ]
  %s = phi i64 [ 0, %between ], [ %s.next, %latch2 ]
  %ok2 = icmp ult i32 %j, %len
  br i1 %ok2, label %latch2, label %oob2
latch2:
  %y = zext i32 %j to i64
  %p = getelementptr i32, ptr addrspace(1) %a, i64 %y
  %v = load i32, ptr addrspace(1) %p
  %w = sext i32 %v to i64
  %s.next = add i64 %s, %w
  %j.next = add nsw i32 %j, 1
  %more2 = icmp slt i32 %j.next, %end
  br i1 %more2, label %loop2, label %exit
oob:
  call void @throw_oob(i32 %i, i32 %len)
  unreachable
oob2:
  call void @throw_oob(i32 %j, i32 %len)
  unreachable
exit:
  %r = phi i64 [ 0, %entry ], [ %s.next, %latch2 ]
  ret i64 %r
}

; The second check compares a difference that overflows if the first one fails.
; The compiler finds that out once this is part of a larger function.
define internal i64 @guarded.body(ptr addrspace(1) %a, i32 %x, i32 %y, ptr addrspace(1) %b, i32 %to) gc "statepoint-example" {
entry:
  %any = icmp sgt i32 %to, 0
  br i1 %any, label %ph, label %exit
ph:
  br label %loop
loop:
  %i = phi i32 [ 0, %ph ], [ %i.next, %latch ]
  %s = phi i64 [ 0, %ph ], [ %s.next, %latch ]
  %xi = zext i32 %i to i64
  %q = getelementptr i32, ptr addrspace(1) %b, i64 %xi
  store i32 7, ptr addrspace(1) %q
  %sane = icmp uge i32 %x, %y
  br i1 %sane, label %second, label %bad
second:
  %t = sub i32 %x, %y
  %ok = icmp ugt i32 %t, 5
  br i1 %ok, label %latch, label %oob
latch:
  %p = getelementptr i32, ptr addrspace(1) %a, i64 %xi
  %v = load i32, ptr addrspace(1) %p
  %w = sext i32 %v to i64
  %s.next = add i64 %s, %w
  %i.next = add nuw nsw i32 %i, 1
  %more = icmp ne i32 %i.next, %to
  br i1 %more, label %loop, label %exit
bad:
  call void @throw_oob(i32 %y, i32 %x)
  unreachable
oob:
  call void @throw_oob(i32 %i, i32 %t)
  unreachable
exit:
  %r = phi i64 [ 0, %entry ], [ %s.next, %latch ]
  ret i64 %r
}
define i64 @guarded(ptr addrspace(1) %a, i32 %x, i32 %y, ptr addrspace(1) %b, i32 %to) gc "statepoint-example" {
  %r = call i64 @guarded.body(ptr addrspace(1) %a, i32 %x, i32 %y, ptr addrspace(1) %b, i32 %to)
  ret i64 %r
}

; The same after the compiler moved both comparisons out of the loop.
define internal i64 @hoisted.body(ptr addrspace(1) %a, i32 %x, i32 %y, ptr addrspace(1) %b, i32 %to) gc "statepoint-example" {
entry:
  %any = icmp sgt i32 %to, 0
  br i1 %any, label %ph, label %exit
ph:
  %t = sub nuw i32 %x, %y
  %sane = icmp uge i32 %x, %y
  %ok = icmp ugt i32 %t, 5
  br label %loop
loop:
  %i = phi i32 [ 0, %ph ], [ %i.next, %latch ]
  %s = phi i64 [ 0, %ph ], [ %s.next, %latch ]
  %xi = zext i32 %i to i64
  %q = getelementptr i32, ptr addrspace(1) %b, i64 %xi
  store i32 7, ptr addrspace(1) %q
  br i1 %sane, label %second, label %bad
second:
  br i1 %ok, label %latch, label %oob
latch:
  %p = getelementptr i32, ptr addrspace(1) %a, i64 %xi
  %v = load i32, ptr addrspace(1) %p
  %w = sext i32 %v to i64
  %s.next = add i64 %s, %w
  %i.next = add nuw nsw i32 %i, 1
  %more = icmp ne i32 %i.next, %to
  br i1 %more, label %loop, label %exit
bad:
  call void @throw_oob(i32 %y, i32 %x)
  unreachable
oob:
  call void @throw_oob(i32 %i, i32 %t)
  unreachable
exit:
  %r = phi i64 [ 0, %entry ], [ %s.next, %latch ]
  ret i64 %r
}
define i64 @hoisted(ptr addrspace(1) %a, i32 %x, i32 %y, ptr addrspace(1) %b, i32 %to) gc "statepoint-example" {
  %r = call i64 @hoisted.body(ptr addrspace(1) %a, i32 %x, i32 %y, ptr addrspace(1) %b, i32 %to)
  ret i64 %r
}

; Downwards, with a wider counter for the end.
define i64 @wide(ptr addrspace(1) %a, i32 %len) gc "statepoint-example" {
entry:
  br label %loop
loop:
  %i = phi i32 [ 99, %entry ], [ %i.next, %latch ]
  %c = phi i64 [ 0, %entry ], [ %c.next, %latch ]
  %s = phi i64 [ 0, %entry ], [ %s.next, %latch ]
  %ok = icmp ult i32 %i, %len
  br i1 %ok, label %latch, label %oob
latch:
  %x = zext i32 %i to i64
  %p = getelementptr i32, ptr addrspace(1) %a, i64 %x
  %v = load i32, ptr addrspace(1) %p
  %w = sext i32 %v to i64
  %s.next = add i64 %s, %w
  %i.next = add nsw i32 %i, -1
  %c.next = add i64 %c, 1
  %more = icmp ne i64 %c.next, 100
  br i1 %more, label %loop, label %exit
oob:
  call void @throw_oob(i32 %i, i32 %len)
  unreachable
exit:
  ret i64 %s.next
}

; The length of the second array is only loaded after the first check. It must
; not be loaded if that check fails: the driver has no second array then.
define i64 @lengths(ptr addrspace(1) %a, ptr addrspace(1) %alen, ptr addrspace(1) %b, ptr addrspace(1) %blen, i32 %from, i32 %to) gc "statepoint-example" {
entry:
  %an = load i32, ptr addrspace(1) %alen, !invariant.load !0
  %any = icmp slt i32 %from, %to
  br i1 %any, label %loop, label %exit
loop:
  %i = phi i32 [ %from, %entry ], [ %i.next, %latch ]
  %ok1 = icmp ult i32 %i, %an
  br i1 %ok1, label %second, label %oob1
second:
  %bn.p = getelementptr i32, ptr addrspace(1) %blen, i64 1
  %bn = load i32, ptr addrspace(1) %bn.p, !invariant.load !0
  %ok2 = icmp ult i32 %i, %bn
  br i1 %ok2, label %latch, label %oob2
latch:
  %x = zext i32 %i to i64
  %p = getelementptr i32, ptr addrspace(1) %a, i64 %x
  %v = load i32, ptr addrspace(1) %p
  %q = getelementptr i32, ptr addrspace(1) %b, i64 %x
  store i32 %v, ptr addrspace(1) %q
  %i.next = add nsw i32 %i, 1
  %more = icmp slt i32 %i.next, %to
  br i1 %more, label %loop, label %exit
oob1:
  call void @throw_oob(i32 %i, i32 %an)
  unreachable
oob2:
  call void @throw_oob(i32 %i, i32 %bn)
  unreachable
exit:
  ret i64 1
}

; The first loop never throws, so the handler with its two loops goes. The last
; of them must not be looked at then.
define i64 @handled(ptr addrspace(1) %a, i32 %len, i32 %to, i32 %from2, i32 %to2) gc "statepoint-example" personality ptr @__gxx_personality_v0 {
entry:
  %fits = icmp ugt i32 %len, 50
  br i1 %fits, label %loop, label %exit
loop:
  %i = phi i32 [ 0, %entry ], [ %i.next, %latch ]
  %s = phi i64 [ 0, %entry ], [ %s.next, %latch ]
  %ok = icmp ult i32 %i, %len
  br i1 %ok, label %latch, label %oob
latch:
  %x = zext i32 %i to i64
  %p = getelementptr i32, ptr addrspace(1) %a, i64 %x
  %v = load i32, ptr addrspace(1) %p
  %w = sext i32 %v to i64
  %s.next = add i64 %s, %w
  %i.next = add nuw nsw i32 %i, 1
  %more = icmp ne i32 %i.next, 10
  br i1 %more, label %loop, label %exit
oob:
  invoke void @throw_oob(i32 %i, i32 %len) to label %dead unwind label %pad
dead:
  unreachable
pad:
  %lp = landingpad { ptr, i32 } catch ptr null
  %any = icmp slt i32 %from2, %to2
  br i1 %any, label %loopB, label %exit
loopB:
  %k = phi i32 [ %from2, %pad ], [ %k.next, %latchB ]
  %okB = icmp ult i32 %k, %len
  br i1 %okB, label %latchB, label %oobB
latchB:
  %xB = zext i32 %k to i64
  %pB = getelementptr i32, ptr addrspace(1) %a, i64 %xB
  store i32 1, ptr addrspace(1) %pB
  %k.next = add nsw i32 %k, 1
  %moreB = icmp slt i32 %k.next, %to2
  br i1 %moreB, label %loopB, label %loopC.pre
loopC.pre:
  %okC = icmp ult i32 %from2, %len
  br label %loopC
loopC:
  %j = phi i32 [ 0, %loopC.pre ], [ %j.next, %latchC ]
  br i1 %okC, label %latchC, label %oobC
latchC:
  %xC = zext i32 %j to i64
  %pC = getelementptr i32, ptr addrspace(1) %a, i64 %xC
  store i32 2, ptr addrspace(1) %pC
  %j.next = add nsw i32 %j, 1
  %moreC = icmp ne i32 %j.next, 8
  br i1 %moreC, label %loopC, label %exit
oobB:
  call void @throw_oob(i32 %k, i32 %len)
  unreachable
oobC:
  call void @throw_oob(i32 %j, i32 %len)
  unreachable
exit:
  %r = phi i64 [ 0, %entry ], [ %s.next, %latch ], [ 1, %pad ], [ 2, %latchC ]
  ret i64 %r
}

; Not managed code: left alone.
define i64 @no_gc(ptr %a, i32 %len, i32 %from, i32 %to) {
entry:
  %any = icmp slt i32 %from, %to
  br i1 %any, label %loop, label %exit
loop:
  %i = phi i32 [ %from, %entry ], [ %i.next, %latch ]
  %s = phi i64 [ 0, %entry ], [ %s.next, %latch ]
  %ok = icmp ult i32 %i, %len
  br i1 %ok, label %latch, label %oob
latch:
  %x = zext i32 %i to i64
  %p = getelementptr i32, ptr %a, i64 %x
  %v = load i32, ptr %p
  %w = sext i32 %v to i64
  %s.next = add i64 %s, %w
  %i.next = add nsw i32 %i, 1
  %more = icmp slt i32 %i.next, %to
  br i1 %more, label %loop, label %exit
oob:
  call void @throw_oob(i32 %i, i32 %len)
  unreachable
exit:
  %r = phi i64 [ 0, %entry ], [ %s.next, %latch ]
  ret i64 %r
}

!0 = !{}
EOF

cat > "$WORK_DIR/driver.cpp" << 'EOF'
#include <climits>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <initializer_list>

struct Oob {
    int32_t index, length;
};

extern "C" {
void scalanative_GC_yield(void) {}
[[noreturn]] void throw_oob(int32_t i, int32_t n) { throw Oob{i, n}; }
int64_t sum(int32_t *, int32_t, int32_t, int32_t);
int64_t sum_poll(int32_t *, int32_t, int32_t, int32_t);
int64_t copy(int32_t *, int32_t, int32_t *, int32_t, int32_t, int32_t, int32_t);
int64_t find(int32_t *, int32_t, int32_t, int32_t, int32_t);
int64_t down(int32_t *, int32_t, int32_t, int32_t);
int64_t down3(int32_t *, int32_t, int32_t, int32_t);
int64_t some(int32_t *, int32_t, int32_t *, int32_t, int32_t, int32_t);
int64_t caught(int32_t *, int32_t, int32_t, int32_t);
int64_t pairs(int32_t *, int32_t, int32_t, int32_t);
int64_t twice(int32_t *, int32_t, int32_t *, int32_t, int32_t, int32_t *);
int64_t guarded(int32_t *, int32_t, int32_t, int32_t *, int32_t);
int64_t hoisted(int32_t *, int32_t, int32_t, int32_t *, int32_t);
int64_t wide(int32_t *, int32_t);
int64_t lengths(int32_t *, int32_t *, int32_t *, int32_t *, int32_t, int32_t);
int64_t handled(int32_t *, int32_t, int32_t, int32_t, int32_t);
int64_t no_gc(int32_t *, int32_t, int32_t, int32_t);
}

enum { Room = 5000 };
static int32_t a[Room], b[Room];

template <class F> static void report(const char *name, F f) {
    memset(b, 0, sizeof b);
    long long r = 0;
    int32_t index = 0, length = -1;
    try {
        r = f();
    } catch (const Oob &e) {
        index = e.index;
        length = e.length;
    }
    uint64_t h = 0;
    for (int32_t v : b) h = h * 1099511628211u + (uint32_t)v;
    printf("%s %lld %d %d %llx\n", name, r, index, length,
           (unsigned long long)h);
}

int main() {
    for (int i = 0; i < Room; i++) a[i] = (int32_t)(i * 2654435761u) >> 3;
    static const int32_t ends[] = {INT_MIN, INT_MIN + 1, -40,  -3,   -1,
                                   0,       1,           2,    7,    16,
                                   33,      64,          2047, 2048, 2050,
                                   4097,    INT_MAX - 1, INT_MAX};
    static const int32_t sizes[] = {0, 1, 2, 7, 8, 33, 64, 2048, 4097};
    for (int32_t n : {0, 99, 100, 101}) report("wide", [=] { return wide(a, n); });
    for (int32_t x : {0, 1, 2, 5, 6, 7, 20, INT_MAX, INT_MIN})
        for (int32_t y : {0, 1, 2, 5, 6, 7, 20, INT_MAX, INT_MIN})
            for (int32_t to : {0, 1, 10}) {
                report("guarded", [=] { return guarded(a, x, y, b, to); });
                report("hoisted", [=] { return hoisted(a, x, y, b, to); });
            }
    for (int32_t n : {0, 50, 51, 100})
        report("handled", [=] { return handled(a, n, 1, 0, 5); });
    for (int32_t n : sizes)
        for (int32_t from : ends)
            for (int32_t to : ends) {
                printf("%d %d %d\n", n, from, to);
                report("sum", [=] { return sum(a, n, from, to); });
                report("sum_poll", [=] { return sum_poll(a, n, from, to); });
                report("down", [=] { return down(a, n, from, to); });
                report("down3", [=] { return down3(a, n, from, to); });
                report("caught", [=] { return caught(a, n, from, to); });
                report("pairs", [=] { return pairs(a, n, from, to); });
                report("no_gc", [=] { return no_gc(a, n, from, to); });
                for (int32_t k : {0, 5, 1500})
                    report("twice", [=] {
                        return twice(a, n, b, from, to, a + k);
                    });
                for (int32_t k : {0, 5, 1500, 4096})
                    report("find", [=] { return find(a, n, from, to, a[k]); });
                for (int32_t m : sizes) {
                    int32_t an = n, bn[] = {0, m};
                    report("lengths", [&] {
                        return lengths(a, &an, b, n ? bn : nullptr, from, to);
                    });
                    report("some", [=] { return some(a, n, b, m, from, to); });
                    for (int32_t shift : {0, 1, -2, INT_MAX})
                        report("copy", [=] {
                            return copy(a, n, b, m, from, to, shift);
                        });
                }
            }
    return 0;
}
EOF

build_and_run() { # <name>
  "$CLANG"++ -O1 -Wno-override-module -funwind-tables -o "$WORK_DIR/$1.bin" \
    "$WORK_DIR/$1.ll" "$WORK_DIR/driver.cpp"
  "$WORK_DIR/$1.bin" > "$WORK_DIR/$1.txt"
}

"$OPT" -load-pass-plugin="$PLUGIN" -passes=loop-simplify,helix-loop-poll,verify -S \
  "$WORK_DIR/loops.ll" -o "$WORK_DIR/pass.ll"
HELIX_SP_RANGE_CHECKS=0 "$OPT" -load-pass-plugin="$PLUGIN" \
  -passes=loop-simplify,helix-loop-poll,verify -S "$WORK_DIR/loops.ll" -o "$WORK_DIR/off.ll"
"$OPT" -load-pass-plugin="$PLUGIN" -passes='default<O2>' -S \
  "$WORK_DIR/loops.ll" -o "$WORK_DIR/o2.ll"
# With everything about the loops already looked up before the step.
"$OPT" -load-pass-plugin="$PLUGIN" \
  -passes='loop-simplify,lcssa,print<scalar-evolution>,helix-loop-poll,verify' -S \
  "$WORK_DIR/loops.ll" -o "$WORK_DIR/warm.ll" 2>/dev/null
for name in loops pass warm o2; do build_and_run "$name"; done

for name in pass warm o2; do
  if ! cmp "$WORK_DIR/loops.txt" "$WORK_DIR/$name.txt"; then
    echo "FAIL: $name differs from the program as written" >&2
    exit 1
  fi
done
# The driver must have seen both ends of every loop.
for case in sum sum_poll copy lengths down down3 pairs some twice guarded hoisted wide; do
  grep -q "^$case .* -1 " "$WORK_DIR/loops.txt"
  grep -q "^$case 0 .* [0-9]* [0-9a-f]*\$" "$WORK_DIR/loops.txt"
done

cat > "$WORK_DIR/check.py" << 'EOF'
import re
import sys

work = sys.argv[1]


def body(name, fn):
    text = open('%s/%s.ll' % (work, name)).read()
    m = re.search(r'^define [^\n]*@%s\(.*?^}' % fn, text, re.M | re.S)
    if not m:
        sys.exit('FAIL: %s: no function %s' % (name, fn))
    return m.group(0)


for fn in ('sum', 'sum_poll', 'copy', 'find', 'down', 'down3', 'some', 'caught',
           'pairs', 'twice', 'wide', 'lengths'):
    if 'helix.range.ok' not in body('pass', fn):
        sys.exit('FAIL: %s: no test in front of the loop' % fn)
for name in ('pass', 'warm'):
    if body(name, 'twice').count('.checked:') < 4:
        sys.exit('FAIL: %s: twice does not have two copies' % name)
# One check after the other, with one copy of the loop for both.
for name in ('pass', 'warm'):
    text = body(name, 'lengths')
    if len(re.findall(r'%helix\.range\.ok\d* = ', text)) != 2:
        sys.exit('FAIL: %s: lengths does not have two tests' % name)
    if len(re.findall(r'^loop\.checked\d*:', text, re.M)) != 1:
        sys.exit('FAIL: %s: lengths does not have one copy' % name)
if 'helix.range' in body('pass', 'no_gc'):
    sys.exit('FAIL: no_gc was rewritten')
if 'helix.range' in open(work + '/off.ll').read():
    sys.exit('FAIL: HELIX_SP_RANGE_CHECKS=0 did not turn the step off')

# Without the exits the loops are vectorized. Some versions of LLVM do that for
# some loops with checks, too, so there is nothing to compare with.
vec = re.compile(r'<\d+ x i32>')
for fn in ('sum', 'sum_poll', 'pairs', 'lengths'):
    if not vec.search(body('o2', fn)):
        sys.exit('FAIL: %s is not vectorized' % fn)
EOF
python3 "$WORK_DIR/check.py" "$WORK_DIR"
echo "PASS: range checks (LLVM $LLVM_MAJOR)"

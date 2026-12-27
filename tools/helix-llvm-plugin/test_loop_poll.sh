#!/usr/bin/env sh
# SPDX-License-Identifier: Apache-2.0
#
# Copyright 2026 Scala Native Contributors
#
# Loop poll strip-mining of the statepoint plugin: a loop whose only calls are
# GC polls keeps its result, polls once per chunk instead of once per
# iteration, and can be vectorized. Runs the test functions natively and
# compares results and poll counts with the untransformed module.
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

cat > "$WORK_DIR/loops.ll" << 'EOF'
target triple = "x86_64-pc-linux-gnu"

declare void @scalanative_GC_yield()
declare void @real_call(i64)
declare void @throw_npe() noreturn
declare void @throw_oob(i32, i32) noreturn
declare void @llvm.memcpy.p0.p0.i64(ptr, ptr, i64, i1)

; Bottom-tested loop, back edge on true.
define i64 @sum_bottom_true(ptr addrspace(1) %a, i64 %n) gc "statepoint-example" {
entry:
  %guard = icmp sgt i64 %n, 0
  br i1 %guard, label %ph, label %exit
ph:
  br label %loop
loop:
  %i = phi i64 [ 0, %ph ], [ %i.next, %loop ]
  %s = phi i64 [ 0, %ph ], [ %s.next, %loop ]
  %p = getelementptr i64, ptr addrspace(1) %a, i64 %i
  %v = load i64, ptr addrspace(1) %p
  %s.next = add i64 %s, %v
  %i.next = add nuw nsw i64 %i, 1
  call void @scalanative_GC_yield()
  %more = icmp slt i64 %i.next, %n
  br i1 %more, label %loop, label %loopexit
loopexit:
  %s.lcssa = phi i64 [ %s.next, %loop ]
  br label %exit
exit:
  %r = phi i64 [ 0, %entry ], [ %s.lcssa, %loopexit ]
  ret i64 %r
}

; Bottom-tested loop, back edge on false.
define i64 @sum_bottom_false(ptr addrspace(1) %a, i64 %n) gc "statepoint-example" {
entry:
  %guard = icmp sgt i64 %n, 0
  br i1 %guard, label %ph, label %exit
ph:
  br label %loop
loop:
  %i = phi i64 [ 0, %ph ], [ %i.next, %loop ]
  %s = phi i64 [ 0, %ph ], [ %s.next, %loop ]
  %p = getelementptr i64, ptr addrspace(1) %a, i64 %i
  %v = load i64, ptr addrspace(1) %p
  %s.next = add i64 %s, %v
  %i.next = add nuw nsw i64 %i, 1
  call void @scalanative_GC_yield()
  %done = icmp sge i64 %i.next, %n
  br i1 %done, label %loopexit, label %loop
loopexit:
  %s.lcssa = phi i64 [ %s.next, %loop ]
  br label %exit
exit:
  %r = phi i64 [ 0, %entry ], [ %s.lcssa, %loopexit ]
  ret i64 %r
}

; Top-tested loop: the latch jumps back unconditionally.
define i64 @sum_top(ptr addrspace(1) %a, i64 %n) gc "statepoint-example" {
entry:
  br label %head
head:
  %i = phi i64 [ 0, %entry ], [ %i.next, %body ]
  %s = phi i64 [ 0, %entry ], [ %s.next, %body ]
  %more = icmp slt i64 %i, %n
  br i1 %more, label %body, label %exit
body:
  %p = getelementptr i64, ptr addrspace(1) %a, i64 %i
  %v = load i64, ptr addrspace(1) %p
  %s.next = add i64 %s, %v
  %i.next = add nuw nsw i64 %i, 1
  call void @scalanative_GC_yield()
  br label %head
exit:
  %r = phi i64 [ %s, %head ]
  ret i64 %r
}

; Two exits: the index of the first element equal to the key, or -1.
define i64 @find(ptr addrspace(1) %a, i64 %n, i64 %key) gc "statepoint-example" {
entry:
  %guard = icmp sgt i64 %n, 0
  br i1 %guard, label %ph, label %exit
ph:
  br label %loop
loop:
  %i = phi i64 [ 0, %ph ], [ %i.next, %latch ]
  %p = getelementptr i64, ptr addrspace(1) %a, i64 %i
  %v = load i64, ptr addrspace(1) %p
  %hit = icmp eq i64 %v, %key
  br i1 %hit, label %found, label %latch
latch:
  %i.next = add nuw nsw i64 %i, 1
  call void @scalanative_GC_yield()
  %more = icmp slt i64 %i.next, %n
  br i1 %more, label %loop, label %missed
found:
  %i.lcssa = phi i64 [ %i, %loop ]
  br label %exit
missed:
  br label %exit
exit:
  %r = phi i64 [ -1, %entry ], [ %i.lcssa, %found ], [ -1, %missed ]
  ret i64 %r
}

; A poll on each of two paths to the latch.
define i64 @sum_two_polls(ptr addrspace(1) %a, i64 %n) gc "statepoint-example" {
entry:
  %guard = icmp sgt i64 %n, 0
  br i1 %guard, label %ph, label %exit
ph:
  br label %loop
loop:
  %i = phi i64 [ 0, %ph ], [ %i.next, %latch ]
  %s = phi i64 [ 0, %ph ], [ %s.next, %latch ]
  %p = getelementptr i64, ptr addrspace(1) %a, i64 %i
  %v = load i64, ptr addrspace(1) %p
  %odd = trunc i64 %v to i1
  br i1 %odd, label %then, label %else
then:
  %t = add i64 %s, %v
  call void @scalanative_GC_yield()
  br label %latch
else:
  %e = sub i64 %s, %v
  call void @scalanative_GC_yield()
  br label %latch
latch:
  %s.next = phi i64 [ %t, %then ], [ %e, %else ]
  %i.next = add nuw nsw i64 %i, 1
  %more = icmp slt i64 %i.next, %n
  br i1 %more, label %loop, label %loopexit
loopexit:
  %s.lcssa = phi i64 [ %s.next, %latch ]
  br label %exit
exit:
  %r = phi i64 [ 0, %entry ], [ %s.lcssa, %loopexit ]
  ret i64 %r
}

; Nested: only the inner loop is rewritten; the outer loop keeps its own poll.
define i64 @sum_nested(ptr addrspace(1) %a, i64 %rows, i64 %cols) gc "statepoint-example" {
entry:
  %g1 = icmp sgt i64 %rows, 0
  %g2 = icmp sgt i64 %cols, 0
  %guard = and i1 %g1, %g2
  br i1 %guard, label %outer.ph, label %exit
outer.ph:
  br label %outer
outer:
  %r = phi i64 [ 0, %outer.ph ], [ %r.next, %outer.latch ]
  %s.o = phi i64 [ 0, %outer.ph ], [ %s.i.lcssa, %outer.latch ]
  %base = mul i64 %r, %cols
  br label %inner
inner:
  %c = phi i64 [ 0, %outer ], [ %c.next, %inner ]
  %s.i = phi i64 [ %s.o, %outer ], [ %s.i.next, %inner ]
  %idx = add i64 %base, %c
  %p = getelementptr i64, ptr addrspace(1) %a, i64 %idx
  %v = load i64, ptr addrspace(1) %p
  %s.i.next = add i64 %s.i, %v
  %c.next = add nuw nsw i64 %c, 1
  call void @scalanative_GC_yield()
  %more.c = icmp slt i64 %c.next, %cols
  br i1 %more.c, label %inner, label %outer.latch
outer.latch:
  %s.i.lcssa = phi i64 [ %s.i.next, %inner ]
  %r.next = add nuw nsw i64 %r, 1
  call void @scalanative_GC_yield()
  %more.r = icmp slt i64 %r.next, %rows
  br i1 %more.r, label %outer, label %outer.exit
outer.exit:
  %s.lcssa = phi i64 [ %s.i.lcssa, %outer.latch ]
  br label %exit
exit:
  %res = phi i64 [ 0, %entry ], [ %s.lcssa, %outer.exit ]
  ret i64 %res
}

; Eight iterations at most: fits in one chunk, the poll goes away.
define i64 @sum_eight(ptr addrspace(1) %a) gc "statepoint-example" {
entry:
  br label %loop
loop:
  %i = phi i64 [ 0, %entry ], [ %i.next, %loop ]
  %s = phi i64 [ 0, %entry ], [ %s.next, %loop ]
  %p = getelementptr i64, ptr addrspace(1) %a, i64 %i
  %v = load i64, ptr addrspace(1) %p
  %s.next = add i64 %s, %v
  %i.next = add nuw nsw i64 %i, 1
  call void @scalanative_GC_yield()
  %more = icmp ult i64 %i.next, 8
  br i1 %more, label %loop, label %exit
exit:
  %r = phi i64 [ %s.next, %loop ]
  ret i64 %r
}

; A real call in the body: the loop is left alone.
define i64 @keep_call(ptr addrspace(1) %a, i64 %n) gc "statepoint-example" {
entry:
  %guard = icmp sgt i64 %n, 0
  br i1 %guard, label %ph, label %exit
ph:
  br label %loop
loop:
  %i = phi i64 [ 0, %ph ], [ %i.next, %loop ]
  %s = phi i64 [ 0, %ph ], [ %s.next, %loop ]
  %p = getelementptr i64, ptr addrspace(1) %a, i64 %i
  %v = load i64, ptr addrspace(1) %p
  %s.next = add i64 %s, %v
  call void @real_call(i64 %v)
  %i.next = add nuw nsw i64 %i, 1
  call void @scalanative_GC_yield()
  %more = icmp slt i64 %i.next, %n
  br i1 %more, label %loop, label %loopexit
loopexit:
  %s.lcssa = phi i64 [ %s.next, %loop ]
  br label %exit
exit:
  %r = phi i64 [ 0, %entry ], [ %s.lcssa, %loopexit ]
  ret i64 %r
}

; A copy of unknown size in the body: one chunk would have no time bound.
define i64 @keep_memcpy(ptr addrspace(1) %a, i64 %n, ptr %dst, ptr %src, i64 %len) gc "statepoint-example" {
entry:
  %guard = icmp sgt i64 %n, 0
  br i1 %guard, label %ph, label %exit
ph:
  br label %loop
loop:
  %i = phi i64 [ 0, %ph ], [ %i.next, %loop ]
  %s = phi i64 [ 0, %ph ], [ %s.next, %loop ]
  %p = getelementptr i64, ptr addrspace(1) %a, i64 %i
  %v = load i64, ptr addrspace(1) %p
  %s.next = add i64 %s, %v
  call void @llvm.memcpy.p0.p0.i64(ptr %dst, ptr %src, i64 %len, i1 false)
  %i.next = add nuw nsw i64 %i, 1
  call void @scalanative_GC_yield()
  %more = icmp slt i64 %i.next, %n
  br i1 %more, label %loop, label %loopexit
loopexit:
  %s.lcssa = phi i64 [ %s.next, %loop ]
  br label %exit
exit:
  %r = phi i64 [ 0, %entry ], [ %s.lcssa, %loopexit ]
  ret i64 %r
}

; Not compiled for the statepoint strategy (runtime C code): left alone.
define i64 @keep_no_gc(ptr %a, i64 %n) {
entry:
  %guard = icmp sgt i64 %n, 0
  br i1 %guard, label %ph, label %exit
ph:
  br label %loop
loop:
  %i = phi i64 [ 0, %ph ], [ %i.next, %loop ]
  %s = phi i64 [ 0, %ph ], [ %s.next, %loop ]
  %p = getelementptr i64, ptr %a, i64 %i
  %v = load i64, ptr %p
  %s.next = add i64 %s, %v
  %i.next = add nuw nsw i64 %i, 1
  call void @scalanative_GC_yield()
  %more = icmp slt i64 %i.next, %n
  br i1 %more, label %loop, label %loopexit
loopexit:
  %s.lcssa = phi i64 [ %s.next, %loop ]
  br label %exit
exit:
  %r = phi i64 [ 0, %entry ], [ %s.lcssa, %loopexit ]
  ret i64 %r
}

; The loop the Scala backend emits for `while (i < a.length) { s += a(i); i += 1 }`
; on an `Array[Int]`: the length is reloaded and the bounds are checked on
; every iteration, and the poll sits on the backward jump.
define i32 @scala_sum(ptr addrspace(1) %arr) gc "statepoint-example" {
entry:
  call void @scalanative_GC_yield()
  br label %head
head:
  %i = phi i32 [ 0, %entry ], [ %i.next, %body ]
  %s = phi i32 [ 0, %entry ], [ %s.next, %body ]
  %nonnull = icmp ne ptr addrspace(1) %arr, null
  br i1 %nonnull, label %test, label %npe
test:
  %len.p = getelementptr { i64, i32, i32 }, ptr addrspace(1) %arr, i32 0, i32 1
  %len.raw = addrspacecast ptr addrspace(1) %len.p to ptr
  %len = load i32, ptr %len.raw, align 4, !tbaa !10, !range !13, !invariant.load !14
  %more = icmp slt i32 %i, %len
  br i1 %more, label %check, label %done
check:
  %len2.p = getelementptr { i64, i32, i32 }, ptr addrspace(1) %arr, i32 0, i32 1
  %len2.raw = addrspacecast ptr addrspace(1) %len2.p to ptr
  %len2 = load i32, ptr %len2.raw, align 4, !tbaa !10, !range !13, !invariant.load !14
  %nonneg = icmp sge i32 %i, 0
  %below = icmp slt i32 %i, %len2
  %inbounds = and i1 %nonneg, %below
  br i1 %inbounds, label %body, label %oob
body:
  %i.wide = zext i32 %i to i64
  %elem.p = getelementptr { { i64, i32, i32 }, [0 x i32] }, ptr addrspace(1) %arr, i32 0, i32 1, i64 %i.wide
  %elem.raw = addrspacecast ptr addrspace(1) %elem.p to ptr
  %elem = load i32, ptr %elem.raw, align 4, !tbaa !12
  %i.next = add i32 %i, 1
  %s.next = add i32 %s, %elem
  call void @scalanative_GC_yield()
  br label %head
done:
  ret i32 %s
npe:
  call void @throw_npe()
  unreachable
oob:
  call void @throw_oob(i32 %i, i32 %len2)
  unreachable
}

!9 = !{!"Scala Native TBAA"}
!10 = !{!11, !11, i64 0}
!11 = !{!"array length i32", !9, i64 0}
!12 = !{!15, !15, i64 0}
!13 = !{i32 0, i32 -2147483648}
!14 = !{}
!15 = !{!"element i32", !9, i64 0}
EOF

cat > "$WORK_DIR/driver.c" << 'EOF'
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

static long polls;
void scalanative_GC_yield(void) { polls++; }
void real_call(int64_t v) { (void)v; }
void throw_npe(void) { abort(); }
void throw_oob(int32_t i, int32_t n) { (void)i; (void)n; abort(); }

int64_t sum_bottom_true(int64_t *, int64_t);
int64_t sum_bottom_false(int64_t *, int64_t);
int64_t sum_top(int64_t *, int64_t);
int64_t find(int64_t *, int64_t, int64_t);
int64_t sum_two_polls(int64_t *, int64_t);
int64_t sum_nested(int64_t *, int64_t, int64_t);
int64_t sum_eight(int64_t *);
int64_t keep_call(int64_t *, int64_t);
int64_t keep_memcpy(int64_t *, int64_t, void *, void *, int64_t);
int64_t keep_no_gc(int64_t *, int64_t);
int32_t scala_sum(void *);

#define N 5000
#define REPORT(name, n, expr)                                                  \
    do {                                                                       \
        polls = 0;                                                             \
        long long r = (long long)(expr);                                       \
        printf("%s %ld %lld %ld\n", name, (long)(n), r, polls);                \
    } while (0)

int main(void) {
    static int64_t a[N];
    for (int i = 0; i < N; i++) a[i] = (int64_t)i * 7 + 3;
    struct {
        int64_t rtti;
        int32_t length;
        int32_t stride;
        int32_t values[N];
    } *arr = malloc(sizeof(*arr));
    arr->rtti = 0;
    arr->length = N;
    arr->stride = 4;
    for (int i = 0; i < N; i++) arr->values[i] = i * 3 + 1;
    char src[64] = {0}, dst[64];

    static const long sizes[] = {0, 1, 2, 1023, 1024, 1025, 2048, 2049, N};
    for (unsigned k = 0; k < sizeof(sizes) / sizeof(sizes[0]); k++) {
        long n = sizes[k];
        REPORT("sum_bottom_true", n, sum_bottom_true(a, n));
        REPORT("sum_bottom_false", n, sum_bottom_false(a, n));
        REPORT("sum_top", n, sum_top(a, n));
        REPORT("find_miss", n, find(a, n, -5));
        REPORT("sum_two_polls", n, sum_two_polls(a, n));
        REPORT("keep_call", n, keep_call(a, n));
        REPORT("keep_memcpy", n, keep_memcpy(a, n, dst, src, 64));
        REPORT("keep_no_gc", n, keep_no_gc(a, n));
    }
    REPORT("find_hit", 3000, find(a, N, a[3000]));
    REPORT("find_first", 0, find(a, N, a[0]));
    REPORT("sum_nested", 3, sum_nested(a, 3, 1500));
    REPORT("sum_nested_wide", 1500, sum_nested(a, 1500, 3));
    REPORT("sum_eight", 8, sum_eight(a));
    REPORT("scala_sum", N, scala_sum(arr));
    arr->length = 0;
    REPORT("scala_sum_empty", 0, scala_sum(arr));
    return 0;
}
EOF

build_and_run() { # <name> <module.ll>
  "$CLANG" -O1 -Wno-override-module -o "$WORK_DIR/$1.bin" "$2" "$WORK_DIR/driver.c"
  "$WORK_DIR/$1.bin" > "$WORK_DIR/$1.txt"
}

# Untransformed module, compiled without the plugin.
build_and_run base "$WORK_DIR/loops.ll"

# The pass alone, on the loops as written.
"$OPT" -load-pass-plugin="$PLUGIN" -passes=helix-loop-poll -S \
  "$WORK_DIR/loops.ll" -o "$WORK_DIR/pass.ll"
"$OPT" -passes=verify -disable-output "$WORK_DIR/pass.ll"
build_and_run pass "$WORK_DIR/pass.ll"

# A smaller chunk, and the pass turned off.
GC_HELIX_LOOP_POLL_STRIDE=64 "$OPT" -load-pass-plugin="$PLUGIN" \
  -passes=helix-loop-poll -S "$WORK_DIR/loops.ll" -o "$WORK_DIR/s64.ll"
build_and_run s64 "$WORK_DIR/s64.ll"
GC_HELIX_LOOP_POLL_STRIDE=0 "$OPT" -load-pass-plugin="$PLUGIN" \
  -passes=helix-loop-poll -S "$WORK_DIR/loops.ll" -o "$WORK_DIR/off.ll"

# The whole pipeline, where the pass runs at its extension point and the
# statepoint pass follows at the end.
"$OPT" -load-pass-plugin="$PLUGIN" -passes='default<O2>' -S \
  "$WORK_DIR/loops.ll" -o "$WORK_DIR/o2.ll"
build_and_run o2 "$WORK_DIR/o2.ll"
"$OPT" -passes='default<O2>' -S "$WORK_DIR/loops.ll" -o "$WORK_DIR/o2-plain.ll"

cat > "$WORK_DIR/check.py" << 'EOF'
import re
import sys

work = sys.argv[1]


def fail(msg):
    print('FAIL: ' + msg)
    sys.exit(1)


def results(name):
    out = {}
    for line in open('%s/%s.txt' % (work, name)):
        case, n, value, polls = line.split()
        out[(case, int(n))] = (int(value), int(polls))
    return out


def body(path, fn):
    text = open(path).read()
    m = re.search(r'^define [^\n]*@%s\(.*?^}' % re.escape(fn), text, re.M | re.S)
    if not m:
        fail('%s: no function %s' % (path, fn))
    return m.group(0)


base = results('base')
STRIP = ('sum_bottom_true', 'sum_bottom_false', 'sum_top', 'find_miss',
         'sum_two_polls', 'scala_sum', 'scala_sum_empty')
KEEP = ('keep_call', 'keep_memcpy', 'keep_no_gc')

# The chunk length is the stride, halved for larger loop bodies so that one
# chunk stays short; it never goes below 16. With a stride of 64 none of these
# loops is large enough to be halved, so the counts are exact there.
MIN_STRIDE = 16


def chunks(n, stride, exact):
    """Polls for n iterations: one per full chunk that is followed by more."""
    lo = max(n - 1, 0) // stride
    hi = n // (stride if exact else MIN_STRIDE)
    return lo, hi


for name, stride, exact in (('pass', 1024, False), ('s64', 64, True),
                            ('o2', 1024, False)):
    got = results(name)
    if got.keys() != base.keys():
        fail('%s: cases differ' % name)
    for key, (value, polls) in sorted(got.items()):
        case, n = key
        base_value, base_polls = base[key]
        if value != base_value:
            fail('%s %s n=%d: result %d, expected %d'
                 % (name, case, n, value, base_value))
        if case in KEEP:
            lo = hi = base_polls
        elif case in STRIP:
            # The Scala loop also polls once on entry.
            extra = 1 if case.startswith('scala_sum') else 0
            lo, hi = chunks(n, stride, exact)
            lo, hi = lo + extra, hi + extra
        elif case == 'find_first':
            lo = hi = 0
        elif case == 'sum_eight':
            # In the whole pipeline the eight iterations are unrolled before
            # the pass runs; straight-line code keeps its polls.
            lo, hi = 0, (8 if name == 'o2' else 0)
        elif case == 'find_hit':
            lo, hi = chunks(3000, stride, exact)
        elif case == 'sum_nested':
            # 3 outer polls, and the inner polls of three rows of 1500.
            lo, hi = chunks(1500, stride, exact)
            lo, hi = 3 + 3 * lo, 3 + 3 * hi
        elif case == 'sum_nested_wide':
            # Three columns always fit in a chunk, but that is not a constant:
            # only the 1500 outer polls remain.
            lo = hi = 1500
        else:
            fail('unchecked case %s' % case)
        if not lo <= polls <= hi:
            fail('%s %s n=%d: %d polls, expected %d..%d (was %d)'
                 % (name, case, n, polls, lo, hi, base_polls))
        if case in STRIP and n >= 1024 and polls * 8 > base_polls:
            fail('%s %s n=%d: %d polls of %d left'
                 % (name, case, n, polls, base_polls))

# Turned off: nothing changes.
src = open(work + '/loops.ll').read()
off = open(work + '/off.ll').read()
if 'helix.poll' in off or off.count('@scalanative_GC_yield()') != src.count('@scalanative_GC_yield()'):
    fail('GC_HELIX_LOOP_POLL_STRIDE=0 still rewrote loops')

# Shape after the pass alone.
single = body(work + '/pass.ll', 'sum_bottom_true')
for block in ('helix.poll.chunk', 'helix.poll.latch', 'helix.poll.split'):
    if block + ':' not in single:
        fail('sum_bottom_true: no block %s' % block)
if 'helix.poll.backedge' in single:
    fail('sum_bottom_true: single exit loop got a second exit')
# An early exit in the body does not change that.
if 'helix.poll.split:' not in body(work + '/pass.ll', 'find'):
    fail('find: chunk test not folded into the latch exit')
# A top-tested loop is rotated first, so it gets the same single exit.
top = body(work + '/pass.ll', 'sum_top')
if 'helix.poll.split:' not in top or 'helix.poll.backedge' in top:
    fail('sum_top: not rotated into the single exit form')
for fn in KEEP:
    if 'helix.poll' in body(work + '/pass.ll', fn):
        fail('%s was rewritten' % fn)
if 'scalanative_GC_yield' in body(work + '/pass.ll', 'sum_eight'):
    fail('sum_eight keeps its poll')

# The point of it: without the poll in the loop, the array loop vectorizes.
vec = re.compile(r'<\d+ x i32>')
if vec.search(body(work + '/o2-plain.ll', 'scala_sum')):
    fail('scala_sum vectorizes with a poll in the loop; the check is void')
if not vec.search(body(work + '/o2.ll', 'scala_sum')):
    fail('scala_sum is not vectorized after strip-mining')
print('OK')
EOF

python3 "$WORK_DIR/check.py" "$WORK_DIR"
echo "PASS: loop poll strip-mining (LLVM $LLVM_MAJOR)"

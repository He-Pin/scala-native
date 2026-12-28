#!/usr/bin/env sh
# SPDX-License-Identifier: Apache-2.0
#
# Copyright 2026 Scala Native Contributors
#
# Loops that poll once per chunk: a late step makes one test of the two at the
# end of an iteration and drops the counter. The loops give the same results
# and poll as often as before, for bounds close to both ends of the type, for
# ranges with nothing in them or more than half of all values, and for chunks
# that end with the loop. Latches of other forms stay, or stay right.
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

cat > "$WORK_DIR/gen.py" << 'PY'
import sys

work, stride = sys.argv[1], 8
SWAP = {'slt': 'sgt', 'sle': 'sge', 'sgt': 'slt', 'sge': 'sle', 'ult': 'ugt',
        'ule': 'uge', 'ugt': 'ult', 'uge': 'ule', 'ne': 'ne'}
NOT = {'slt': 'sge', 'sle': 'sgt', 'sgt': 'sle', 'sge': 'slt', 'ult': 'uge',
       'ule': 'ugt', 'ugt': 'ule', 'uge': 'ult', 'ne': 'eq'}

# Test, step, flags of the addition, and whether the step can do the loop.
SHAPES = [
    ('ne', 1, '', True), ('ne', -1, '', True), ('ne', 3, '', False),
    ('slt', 1, 'nsw', True), ('slt', 1, '', True), ('slt', 3, 'nsw', True),
    ('slt', 3, '', False), ('sle', 1, 'nsw', True), ('sle', 3, 'nsw', True),
    ('sle', 1, '', False), ('sgt', -1, 'nsw', True), ('sgt', -3, 'nsw', True),
    ('sgt', -3, '', False), ('sge', -1, 'nsw', True), ('sge', -3, 'nsw', True),
    ('sge', -1, '', False), ('ult', 1, 'nuw', True), ('ult', 3, 'nuw', True),
    ('ult', 3, '', False), ('ule', 1, 'nuw', True), ('ule', 3, 'nuw', True),
    ('ule', 1, '', False), ('ugt', -1, '', True), ('ugt', -3, '', False),
    ('uge', -1, '', False),
]

ll = ['target triple = "x86_64-pc-linux-gnu"',
      'declare void @scalanative_GC_yield()']
decl, calls, does, doesnt = [], [], [], []


def runs(ty, pred, step, flags, on_next, a, b):
    """Whether the loop ends soon and without a poison value."""
    bits = int(ty[1:])
    mask, low = (1 << bits) - 1, 1 << (bits - 1)
    i = a
    for _ in range(100):
        n = i + step
        if flags == 'nsw' and not -low <= n < low:
            return False
        if flags == 'nuw' and not (i & mask) + step <= mask:
            return False
        n = ((n + low) & mask) - low
        x, y = (n if on_next else i), b
        if pred[0] == 'u':
            x, y = x & mask, y & mask
        i = n
        if not {'lt': x < y, 'le': x <= y, 'gt': x > y, 'ge': x >= y,
                'ne': x != y}[pred[-2:]]:
            return True
    return False


def emit(name, ty, pred, step, flags, on_next, form, good):
    # 0: as written, 1: swapped operands, 2: true leaves, and the test is
    # used behind the loop, 3: the exit has another way in.
    tested, op = '%i.next' if on_next else '%i', pred
    ops = (tested, '%to')
    if form == 1:
        op, ops = SWAP[op], ('%to', tested)
    if form == 2:
        op = NOT[op]
    way = ('%exit', '%loop') if form == 2 else ('%loop', '%exit')
    skip = form == 3
    ll.append('''
define i64 @%s(%s %%from, %s %%to) gc "statepoint-example" {
entry:
  %s
loop:
  %%i = phi %s [ %%from, %%entry ], [ %%i.next, %%loop ]
  %%s = phi i64 [ 7, %%entry ], [ %%s.next, %%loop ]
  %%w = %s
  %%h = mul i64 %%s, 31
  %%s.next = add i64 %%h, %%w
  %%i.next = add %s %s %%i, %d
  call void @scalanative_GC_yield()
  %%more = icmp %s %s %s, %s
  br i1 %%more, label %s, label %s
exit:
  %%r = phi i64 [ %%s.next, %%loop ]%s
  %s
  ret i64 %%r2
}''' % (name, ty, ty,
        ('%skip = icmp eq ' + ty + ' %from, 5\n'
         '  br i1 %skip, label %exit, label %loop') if skip
        else 'br label %loop',
        ty, 'sext i32 %i to i64' if ty == 'i32' else 'add i64 %i, 0',
        flags, ty, step, op, ty,
        ops[0], ops[1], way[0], way[1], ', [ 1, %entry ]' if skip else '',
        '%m = zext i1 %more to i64\n  %r2 = add i64 %r, %m' if form == 2
        else '%r2 = add i64 %r, 0'))
    (does if good else doesnt).append(name)
    ctype = 'int%s_t' % ty[1:]
    decl.append('int64_t %s(%s, %s);' % (name, ctype, ctype))
    low = 1 << (int(ty[1:]) - 1)
    top = low - 1
    cases = set()
    for start in (-low, top, 0, -2, 5, -low + 100, top - 100):
        for off in (0, 1, -1, 2):
            for d in (0, 1, 2, 6, 7, 8, 9, 15, 16, 17, 40, -1, -9):
                a = start + off
                b = a + d * step + (1 if d == 7 else 0)
                a, b = (((v + low) & (2 * low - 1)) - low for v in (a, b))
                if runs(ty, pred, step, flags, on_next, a, b):
                    cases.add((a, b))
    if len(cases) < 40:
        sys.exit('error: %d cases for %s' % (len(cases), name))
    text = lambda v: '(-%dLL - 1)' % top if v == -low else '%dLL' % v
    calls.append('  { static const long long A[][2] = {%s};' % ', '.join(
        '{%s, %s}' % (text(a), text(b)) for a, b in sorted(cases)))
    calls.append('    for (unsigned c = 0; c < sizeof A / sizeof *A; c++)')
    calls.append('      REPORT(%s, (%s)A[c][0], (%s)A[c][1]); }'
                 % (name, ctype, ctype))


for n, (pred, step, flags, good) in enumerate(SHAPES):
    for on_next in (True, False):
        ty = 'i32' if (n + on_next) % 3 else 'i64'
        emit('%s_%s%d%s_%s' % (pred, 'm' if step < 0 else '', abs(step), flags,
                               'next' if on_next else 'cur'),
             ty, pred, step, flags, on_next, (n + 2 * on_next) % 4, good)
# The bound moves with the loop, and a variable that doubles.
ll.append('''
define i64 @moving(i32 %from, i32 %to) gc "statepoint-example" {
entry:
  br label %loop
loop:
  %i = phi i32 [ %from, %entry ], [ %i.next, %loop ]
  %n = phi i32 [ %to, %entry ], [ %n.next, %loop ]
  %i.next = add nsw i32 %i, 2
  %n.next = add nsw i32 %n, 1
  call void @scalanative_GC_yield()
  %more = icmp slt i32 %i.next, %n.next
  br i1 %more, label %loop, label %exit
exit:
  %r = zext i32 %i.next to i64
  ret i64 %r
}
define i64 @doubling(i32 %from, i32 %to) gc "statepoint-example" {
entry:
  br label %loop
loop:
  %i = phi i32 [ %from, %entry ], [ %i.next, %loop ]
  %i.next = shl i32 %i, 1
  call void @scalanative_GC_yield()
  %more = icmp slt i32 %i.next, %to
  br i1 %more, label %loop, label %exit
exit:
  %r = zext i32 %i.next to i64
  ret i64 %r
}''')
doesnt += ['moving', 'doubling']
for name in ('moving', 'doubling'):
    decl.append('int64_t %s(int32_t, int32_t);' % name)
    calls.append('  for (int n = 1; n < 1 << 20; n += n / 2 + 1)'
                 ' REPORT(%s, 1, n);' % name)

open(work + '/loops.ll', 'w').write('\n'.join(ll) + '\n')
open(work + '/does.txt', 'w').write('\n'.join(does))
open(work + '/doesnt.txt', 'w').write('\n'.join(doesnt))
open(work + '/driver.c', 'w').write('''#include <stdint.h>
#include <stdio.h>
static long polls;
void scalanative_GC_yield(void) { polls++; }
#define REPORT(f, a, b) do { long long r; polls = 0; r = f(a, b);           \\
  printf("%%s %%lld %%lld: %%lld polls %%ld\\n", #f, (long long)(a),           \\
         (long long)(b), r, polls); } while (0)
%s
int main(void) {
%s
  return 0;
}
''' % ('\n'.join(decl), '\n'.join(calls)))

# Ranges that take too long to run through. The third poll leaves the loop.
wide = ['target triple = "x86_64-pc-linux-gnu"', '@seen = external global i64',
        'declare void @scalanative_GC_yield()']
decl, calls = [], []
for pred, step, flags, a, b in (
        ('ne', 1, '', '-5', '-9'), ('ne', -1, '', '-9', '-5'),
        ('ne', 1, '', '0', '-1294967296'), ('ne', -1, '', '0', '1294967296'),
        ('slt', 1, 'nsw', '-2000000000', '2000000000'),
        ('slt', 3, 'nsw', '-2000000000', '2000000000'),
        ('sle', 1, 'nsw', '-2000000000', '2000000000'),
        ('sgt', -1, 'nsw', '2000000000', '-2000000000'),
        ('sge', -3, 'nsw', '2000000000', '-2000000000'),
        ('ult', 1, 'nuw', '3', '-3'), ('ule', 3, 'nuw', '3', '-30'),
        ('ugt', -1, '', '-3', '3')):
    name = 'wide%d' % len(decl)
    wide.append('''
define void @%s(i32 %%from, i32 %%to) gc "statepoint-example" {
entry:
  br label %%loop
loop:
  %%i = phi i32 [ %%from, %%entry ], [ %%i.next, %%loop ]
  %%s = phi i64 [ 7, %%entry ], [ %%s.next, %%loop ]
  %%w = sext i32 %%i to i64
  %%h = mul i64 %%s, 31
  %%s.next = add i64 %%h, %%w
  store i64 %%s.next, ptr @seen
  %%i.next = add %s i32 %%i, %d
  call void @scalanative_GC_yield()
  %%more = icmp %s i32 %%i.next, %%to
  br i1 %%more, label %%loop, label %%exit
exit:
  ret void
}''' % (name, flags, step, pred))
    decl.append('void %s(int32_t, int32_t);' % name)
    calls.append('  if (!setjmp(out)) { polls = 0; %s(%s, %s); }\n'
                 '  printf("%s %%lld polls %%d\\n", seen, polls);'
                 % (name, a, b, name))
open(work + '/wide.ll', 'w').write('\n'.join(wide) + '\n')
open(work + '/wide.c', 'w').write('''#include <setjmp.h>
#include <stdint.h>
#include <stdio.h>
long long seen;
static volatile int polls;
static jmp_buf out;
void scalanative_GC_yield(void) { if (++polls == 3) longjmp(out, 1); }
%s
int main(void) {
%s
  return 0;
}
''' % ('\n'.join(decl), '\n'.join(calls)))
PY
python3 "$WORK_DIR/gen.py" "$WORK_DIR"

# Latches as other passes could leave them, with a counter that `%poll` or the
# way in sets back to 0. `yes` in front of the function: the step does it.
cat > "$WORK_DIR/forms.ll" << 'LL'
declare void @scalanative_GC_yield()
declare void @tick(i32)
; yes
define void @shared(i32 %from, i32 %to) gc "statepoint-example" {
entry:
  br label %l
l:
  %i = phi i32 [ %from, %entry ], [ %ij, %j ]
  %c = phi i32 [ 0, %entry ], [ %cj, %j ]
  call void @tick(i32 %i)
  %i.next = add nsw i32 %i, 1
  %c.next = add i32 %c, 1
  %own = icmp slt i32 %i.next, %to
  %full = icmp ult i32 %c.next, 8
  %b = and i1 %own, %full
  br i1 %b, label %j, label %split
j:
  %ij = phi i32 [ %i.next, %l ], [ %i.next, %poll ]
  %cj = phi i32 [ %c.next, %l ], [ 0, %poll ]
  br label %l
split:
  br i1 %own, label %poll, label %x
poll:
  call void @scalanative_GC_yield()
  br label %j
x:
  ret void
}
; no: %entry leads to the header and to the shared block, with other values
define void @two_edges(i32 %from, i32 %to) gc "statepoint-example" {
entry:
  %k = icmp slt i32 %from, 10
  br i1 %k, label %l, label %j
j:
  %ij = phi i32 [ 1, %entry ], [ %i.next, %l ], [ %i.next, %poll ]
  %cj = phi i32 [ 0, %entry ], [ %c.next, %l ], [ 0, %poll ]
  br label %l
l:
  %i = phi i32 [ %from, %entry ], [ %ij, %j ]
  %c = phi i32 [ 0, %entry ], [ %cj, %j ]
  call void @tick(i32 %i)
  %i.next = add nsw i32 %i, 1
  %c.next = add i32 %c, 1
  %own = icmp slt i32 %i.next, %to
  %full = icmp ult i32 %c.next, 8
  %b = and i1 %own, %full
  br i1 %b, label %j, label %split
split:
  br i1 %own, label %poll, label %x
poll:
  call void @scalanative_GC_yield()
  br label %j
x:
  ret void
}
; no: the bound comes in through the shared block, the only way to the header
define void @one_way(i32 %from, i32 %to) gc "statepoint-example" {
entry:
  br label %j
j:
  %ij = phi i32 [ %from, %entry ], [ %i.next, %poll ], [ %i.next, %l ]
  %cj = phi i32 [ 0, %entry ], [ 0, %poll ], [ %c.next, %l ]
  %nj = phi i32 [ %to, %entry ], [ %n.next, %poll ], [ %n.next, %l ]
  br label %l
l:
  %i = phi i32 [ %ij, %j ]
  %c = phi i32 [ %cj, %j ]
  call void @tick(i32 %i)
  %i.next = add nsw i32 %i, 1
  %c.next = add i32 %c, 1
  %n.next = add nsw i32 %nj, -1
  %own = icmp slt i32 %i.next, %nj
  %full = icmp ult i32 %c.next, 8
  %b = and i1 %own, %full
  br i1 %b, label %j, label %split
split:
  br i1 %own, label %poll, label %x
poll:
  call void @scalanative_GC_yield()
  br label %j
x:
  ret void
}
; no: the last test is not asked, and %i.next may have wrapped there
define void @count_first(i32 %from, i32 %to) gc "statepoint-example" {
entry:
  br label %l
l:
  %i = phi i32 [ %from, %entry ], [ %i.next, %l ]
  %c = phi i32 [ 0, %entry ], [ %c.next, %l ]
  call void @tick(i32 %i)
  %i.next = add nsw i32 %i, 1
  %c.next = add i32 %c, 1
  %own = icmp sle i32 %i.next, %to
  %full = icmp ult i32 %c.next, 8
  %b = select i1 %full, i1 %own, i1 false
  br i1 %b, label %l, label %x
x:
  ret void
}
; no: the same for a step that can miss the end
define void @count_first_far(i32 %from, i32 %to) gc "statepoint-example" {
entry:
  br label %l
l:
  %i = phi i32 [ %from, %entry ], [ %i.next, %l ]
  %c = phi i32 [ 0, %entry ], [ %c.next, %l ]
  call void @tick(i32 %i)
  %i.next = add nsw i32 %i, 3
  %c.next = add i32 %c, 1
  %own = icmp sge i32 %i.next, %to
  %full = icmp uge i32 %c.next, 8
  %b = select i1 %full, i1 true, i1 %own
  br i1 %b, label %x, label %l
x:
  ret void
}
; no: the same for a flag that the test does not go by
define void @count_first_ne(i32 %from, i32 %to) gc "statepoint-example" {
entry:
  br label %l
l:
  %i = phi i32 [ %from, %entry ], [ %i.next, %l ]
  %c = phi i32 [ 0, %entry ], [ %c.next, %l ]
  call void @tick(i32 %i)
  %i.next = add nsw i32 %i, 1
  %c.next = add i32 %c, 1
  %own = icmp ne i32 %i.next, %to
  %full = icmp ult i32 %c.next, 8
  %b = select i1 %full, i1 %own, i1 false
  br i1 %b, label %l, label %x
x:
  ret void
}
; yes: asked in every iteration
define void @own_first(i32 %from, i32 %to) gc "statepoint-example" {
entry:
  br label %l
l:
  %i = phi i32 [ %from, %entry ], [ %i.next, %l ]
  %c = phi i32 [ 0, %entry ], [ %c.next, %l ]
  call void @tick(i32 %i)
  %i.next = add nsw i32 %i, 1
  %c.next = add i32 %c, 1
  %own = icmp sle i32 %i.next, %to
  %full = icmp ult i32 %c.next, 8
  %b = select i1 %own, i1 %full, i1 false
  br i1 %b, label %l, label %x
x:
  ret void
}
; no: one test twice
define void @same(i32 %from, i32 %to) gc "statepoint-example" {
entry:
  br label %l
l:
  %c = phi i32 [ 0, %entry ], [ %c.next, %l ]
  call void @tick(i32 %c)
  %c.next = add i32 %c, 1
  %full = icmp ult i32 %c.next, 8
  %b = and i1 %full, %full
  br i1 %b, label %l, label %x
x:
  ret void
}
; no: %j lies in front of every way into the loop, which uses its values
define void @shared_first(i32 %from, i32 %to) gc "statepoint-example" {
entry:
  br label %j
j:
  %ij = phi i32 [ %from, %entry ], [ %i.next, %l ]
  %cj = phi i32 [ 0, %entry ], [ %c.next, %l ]
  %xj = phi i32 [ 100, %entry ], [ %x.next, %l ]
  br label %l
l:
  %i = phi i32 [ %ij, %j ], [ %i.next, %poll ]
  %c = phi i32 [ %cj, %j ], [ 0, %poll ]
  call void @tick(i32 %xj)
  %x.next = add i32 %xj, 7
  %i.next = add nsw i32 %i, 1
  %c.next = add i32 %c, 1
  %own = icmp slt i32 %i.next, %to
  %full = icmp ult i32 %c.next, 8
  %b = and i1 %own, %full
  br i1 %b, label %j, label %split
split:
  br i1 %own, label %poll, label %x
poll:
  call void @scalanative_GC_yield()
  br label %l
x:
  ret void
}
; no: the same for the bound
define void @bound_first(i32 %from, i32 %to) gc "statepoint-example" {
entry:
  br label %j
j:
  %ij = phi i32 [ %from, %entry ], [ %i.next, %l ]
  %cj = phi i32 [ 0, %entry ], [ %c.next, %l ]
  %nj = phi i32 [ %to, %entry ], [ %n.next, %l ]
  br label %l
l:
  %i = phi i32 [ %ij, %j ], [ %i.next, %poll ]
  %c = phi i32 [ %cj, %j ], [ 0, %poll ]
  call void @tick(i32 %i)
  %n.next = add nsw i32 %nj, -1
  %i.next = add nsw i32 %i, 1
  %c.next = add i32 %c, 1
  %own = icmp slt i32 %i.next, %nj
  %full = icmp ult i32 %c.next, 8
  %b = and i1 %own, %full
  br i1 %b, label %j, label %split
split:
  br i1 %own, label %poll, label %x
poll:
  call void @scalanative_GC_yield()
  br label %l
x:
  ret void
}
; no: the chunks are shorter than the counter says
define void @late_start(i32 %from, i32 %to) gc "statepoint-example" {
entry:
  br label %chunk
chunk:
  %ij = phi i32 [ %from, %entry ], [ %i.next, %poll ]
  br label %l
l:
  %i = phi i32 [ %ij, %chunk ], [ %i.next, %l ]
  %c = phi i32 [ 5, %chunk ], [ %c.next, %l ]
  %i.next = add nsw i32 %i, 1
  %c.next = add i32 %c, 1
  %own = icmp slt i32 %i.next, %to
  call void @tick(i32 %i)
  %full = icmp ult i32 %c.next, 8
  %b = and i1 %own, %full
  br i1 %b, label %l, label %split
split:
  br i1 %own, label %poll, label %x
poll:
  call void @scalanative_GC_yield()
  br label %chunk
x:
  ret void
}
; yes: the test of the loop has other uses in it
define void @used_inside(i32 %from, i32 %to) gc "statepoint-example" {
entry:
  br label %chunk
chunk:
  %ij = phi i32 [ %from, %entry ], [ %i.next, %poll ]
  %wj = phi i1 [ false, %entry ], [ %own, %poll ]
  br label %l
l:
  %i = phi i32 [ %ij, %chunk ], [ %i.next, %l ]
  %c = phi i32 [ 0, %chunk ], [ %c.next, %l ]
  %was = phi i1 [ %wj, %chunk ], [ %own, %l ]
  %i.next = add nsw i32 %i, 1
  %c.next = add i32 %c, 1
  %own = icmp slt i32 %i.next, %to
  %own32 = zext i1 %own to i32
  %seen = select i1 %was, i32 %own32, i32 7
  call void @tick(i32 %seen)
  %full = icmp ult i32 %c.next, 8
  %b = and i1 %own, %full
  br i1 %b, label %l, label %split
split:
  br i1 %own, label %poll, label %x
poll:
  call void @scalanative_GC_yield()
  br label %chunk
x:
  ret void
}
; yes: the exit has another way in, and a value from the test of the loop
define void @used_behind(i32 %from, i32 %to) gc "statepoint-example" {
entry:
  %k = icmp slt i32 %from, 3
  br i1 %k, label %chunk, label %split
chunk:
  %ij = phi i32 [ %from, %entry ], [ %at, %poll ]
  br label %l
l:
  %i = phi i32 [ %ij, %chunk ], [ %i.next, %l ]
  %c = phi i32 [ 0, %chunk ], [ %c.next, %l ]
  %i.next = add nsw i32 %i, 1
  %c.next = add i32 %c, 1
  %own = icmp slt i32 %i.next, %to
  call void @tick(i32 %i)
  %full = icmp ult i32 %c.next, 8
  %b = and i1 %own, %full
  br i1 %b, label %l, label %split
split:
  %more = phi i1 [ false, %entry ], [ %own, %l ]
  %at = phi i32 [ 0, %entry ], [ %i.next, %l ]
  call void @tick(i32 %at)
  br i1 %more, label %poll, label %x
poll:
  call void @scalanative_GC_yield()
  br label %chunk
x:
  ret void
}
LL
# The first form again, with values for a debugger in the shared block.
{
  echo 'declare void @llvm.dbg.value(metadata, metadata, metadata)'
  sed -n '/@shared(/,/^}/p; /^declare/p' "$WORK_DIR/forms.ll" |
    sed -e 's/"statepoint-example" {/"statepoint-example" !dbg !5 {/' \
      -e 's/^  br label %l$/  call void @llvm.dbg.value(metadata i32 IJ, metadata !8, metadata !DIExpression()), !dbg !9\n&/' \
      -e 's/^  %b = and.*/&\n  call void @llvm.dbg.value(metadata i1 %own, metadata !8, metadata !DIExpression()), !dbg !9/' |
    awk '/^entry:/ { v = "%from" } /^j:/ { v = "%ij" } { sub(/IJ/, v); print }'
  cat << 'LL'
!llvm.dbg.cu = !{!0}
!llvm.module.flags = !{!3, !4}
!0 = distinct !DICompileUnit(language: DW_LANG_C99, file: !1, producer: "x", isOptimized: true, runtimeVersion: 0, emissionKind: FullDebug)
!1 = !DIFile(filename: "a.c", directory: "/")
!3 = !{i32 2, !"Dwarf Version", i32 4}
!4 = !{i32 2, !"Debug Info Version", i32 3}
!5 = distinct !DISubprogram(name: "f", scope: !1, file: !1, line: 1, type: !6, unit: !0, spFlags: DISPFlagDefinition)
!6 = !DISubroutineType(types: !7)
!7 = !{}
!8 = !DILocalVariable(name: "m", scope: !5, file: !1, line: 2, type: !10)
!9 = !DILocation(line: 3, column: 1, scope: !5)
!10 = !DIBasicType(name: "int", size: 32, encoding: DW_ATE_signed)
LL
} > "$WORK_DIR/debug.ll"

"$CLANG" -O1 -c "$WORK_DIR/driver.c" -o "$WORK_DIR/driver.o"
build_and_run() {
  "$CLANG" -O0 -no-pie -Wno-override-module -o "$WORK_DIR/$1.bin" \
    "$WORK_DIR/$1.ll" "$WORK_DIR/${2:-driver}.o"
  "$WORK_DIR/$1.bin" > "$WORK_DIR/$1.txt"
}
passes() {
  "$OPT" -load-pass-plugin="$PLUGIN" -passes="$1" -S "$WORK_DIR/$2.ll" \
    -o "$WORK_DIR/$3.ll"
}

"$CLANG" -O1 -c "$WORK_DIR/wide.c" -o "$WORK_DIR/wide.o"

passes 'function(helix-chunk-latch,verify)' forms forms.out
passes 'function(verify)' forms forms.in
python3 - "$WORK_DIR" << 'PY'
import re
import sys

text = [open(sys.argv[1] + '/' + n).read()
        for n in ('forms.ll', 'forms.in.ll', 'forms.out.ll')]
want = dict((n, w == 'yes') for w, n in
            re.findall(r'^; (yes|no)[^\n]*\ndefine void @(\w+)', text[0], re.M))
before, after = ({re.match(r'\w+', f)[0]: f.split('\n}')[0]
                  for f in t.split('\ndefine void @')[1:]} for t in text[1:])
if len(want) != 13:
    sys.exit('FAIL: %d forms' % len(want))
for name, does in want.items():
    if does and re.search(r'%c = phi', after[name]):
        sys.exit('FAIL: the counter of @%s is still there' % name)
    if not does and before[name] != after[name]:
        sys.exit('FAIL: @%s was rewritten' % name)
PY
cat > "$WORK_DIR/forms.c" << 'C'
#include <stdio.h>
static unsigned long long trace;
static int ticks, polls;
void tick(int i) { trace = trace * 31 + (unsigned)i; ticks++; }
void scalanative_GC_yield(void) { trace = trace * 37 + 5; polls++; }
#define F(f) void f(int, int); static void run_##f(void) {                    \
  for (int from = -2; from < 4; from++) for (int to = -3; to < 40; to++) {    \
    trace = ticks = polls = 0; f(from, to);                                   \
    printf("%s %d %d: %llx %d %d\n", #f, from, to, trace, ticks, polls); } }
#include "forms.inc"
#undef F
#define F(f) run_##f();
int main(void) {
#include "forms.inc"
  return 0;
}
C
sed -n 's/^define void @\([a-z_]*\)(.*/F(\1)/p' "$WORK_DIR/forms.ll" \
  > "$WORK_DIR/forms.inc"
"$CLANG" -O1 -c "$WORK_DIR/forms.c" -o "$WORK_DIR/forms.o"
build_and_run forms.in forms
build_and_run forms.out forms
if ! cmp "$WORK_DIR/forms.in.txt" "$WORK_DIR/forms.out.txt"; then
  echo "FAIL: a form does something else, or polls in other iterations" >&2
  exit 1
fi
passes 'function(helix-chunk-latch,verify)' debug debug.out
if grep -q '%c = phi' "$WORK_DIR/debug.out.ll"; then
  echo "FAIL: debug values keep the counter" >&2
  exit 1
fi

export GC_HELIX_LOOP_POLL_STRIDE=8
build_and_run loops
# As the poll step leaves the loop, with the blocks it leaves empty folded, and
# as the other loop passes leave it. Last, chunks of three.
for prep in verify simplifycfg \
  'loop(indvars),instcombine,simplifycfg,early-cse,verify' \
  'verify,verify'; do
  if [ "$prep" = verify,verify ]; then GC_HELIX_LOOP_POLL_STRIDE=3; fi
  passes "function(loop-simplify,helix-loop-poll,$prep)" wide wide2
  passes 'function(helix-chunk-latch,verify)' wide2 wide1
  build_and_run wide2 wide
  build_and_run wide1 wide
  if ! cmp "$WORK_DIR/wide2.txt" "$WORK_DIR/wide1.txt" ||
    [ "$(grep -c 'polls 3$' "$WORK_DIR/wide1.txt")" -ne 12 ]; then
    echo "FAIL: long ranges do not poll as before after $prep" >&2
    exit 1
  fi
  passes "function(loop-simplify,helix-loop-poll,$prep)" loops two
  passes 'function(helix-chunk-latch,verify)' two one
  build_and_run two
  build_and_run one
  if ! cmp "$WORK_DIR/two.txt" "$WORK_DIR/one.txt"; then
    echo "FAIL: one test and two tests differ after $prep" >&2
    exit 1
  fi
  sed 's/ polls .*//' "$WORK_DIR/loops.txt" > "$WORK_DIR/want.txt"
  sed 's/ polls .*//' "$WORK_DIR/one.txt" > "$WORK_DIR/got.txt"
  if ! cmp "$WORK_DIR/want.txt" "$WORK_DIR/got.txt"; then
    echo "FAIL: the loops differ from the program as written after $prep" >&2
    exit 1
  fi
  python3 - "$WORK_DIR" "$prep" << 'PY'
import re
import sys

work, prep = sys.argv[1:]
text = {}
for name in ('two', 'one'):
    text[name] = {
        re.search(r'@(\w+)\(', f)[1]: re.sub(r' *; preds.*', '', f.split('\n}')[0])
        for f in open('%s/%s.ll' % (work, name)).read().split('\ndefine ')[1:]}
counts = re.compile(r'%helix\.poll\.count\S* = phi')
# LLVM itself makes one test of some, with the counter.
merged = re.compile(r'icmp eq i32 %helix\.poll\.count\S*, %')
done = 0
for fn in open(work + '/does.txt').read().split():
    if not counts.search(text['two'][fn]):
        sys.exit('FAIL: %s: no counter to start with after %s' % (fn, prep))
    if merged.search(text['two'][fn]):
        continue
    done += 1
    if counts.search(text['one'][fn]):
        sys.exit('FAIL: %s: the counter is still there after %s' % (fn, prep))
if done < 25:
    sys.exit('FAIL: only %d loops to look at after %s' % (done, prep))
if 'indvars' not in prep:
    # The other passes may give these a form that can be done.
    for fn in open(work + '/doesnt.txt').read().split():
        if text['one'][fn] != text['two'][fn]:
            sys.exit('FAIL: %s was rewritten after %s' % (fn, prep))
PY
done
GC_HELIX_LOOP_POLL_STRIDE=8

# The whole pipeline, with and without the step.
stats() {
  HELIX_SP_PLUGIN_STATS=1 HELIX_SP_VERIFY=1 "$OPT" -load-pass-plugin="$PLUGIN" \
    -passes='default<O2>' -S "$WORK_DIR/loops.ll" -o "$WORK_DIR/$1.ll" \
    2> "$WORK_DIR/$1.err"
  if grep "VERIFY FAIL" "$WORK_DIR/$1.err"; then exit 1; fi
  sed -n 's/.* chunk_latches=\([0-9]*\).*/\1/p' "$WORK_DIR/$1.err" |
    awk '{ n += $1 } END { print n + 0 }'
}
ON=$(stats on)
OFF=$(HELIX_SP_CHUNK_LATCH=0 stats off)
if [ "$ON" -lt 20 ] || [ "$OFF" -ne 0 ]; then
  echo "FAIL: $ON loops with the step, $OFF without" >&2
  exit 1
fi
for name in on off; do
  build_and_run "$name"
  sed 's/ polls .*//' "$WORK_DIR/$name.txt" > "$WORK_DIR/got.txt"
  if ! cmp "$WORK_DIR/want.txt" "$WORK_DIR/got.txt"; then
    echo "FAIL: O2 with the step $name differs from the program as written" >&2
    exit 1
  fi
done
if ! cmp "$WORK_DIR/on.txt" "$WORK_DIR/off.txt"; then
  echo "FAIL: O2 polls in other iterations with the step" >&2
  exit 1
fi
echo "PASS: chunk latches (LLVM $LLVM_MAJOR)"

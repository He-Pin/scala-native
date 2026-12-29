#!/usr/bin/env sh
# SPDX-License-Identifier: Apache-2.0
#
# Copyright 2026 Scala Native Contributors
#
# Loops that load references, see HelixBarrierLoops.h. A driver plays the
# collector: at a poll it starts to move the objects, which leaves garbage at
# the old addresses, and at a later one it is done. The same goes for marking,
# which wants to hear of every reference that is overwritten. Compares results
# and polls with the program as written.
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
import re
import sys

work = sys.argv[1]
STATE = '@scalanative_GC_helix_state'
RECORD = '{ i8, i8, i8, i8, i64, i64, i64, i64, ptr, ptr, ptr }'
ll = ['''target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"
%s = external global %s
declare void @scalanative_GC_yield()
declare preserve_mostcc ptr @scalanative_GC_helix_load_barrier(ptr, ptr) #0
declare preserve_mostcc void @scalanative_GC_helix_satb_barrier(ptr) #1
declare void @real_call()
declare void @throw_oob(i32) noreturn
attributes #0 = { cold noinline nounwind willreturn memory(inaccessiblemem: readwrite) }
attributes #1 = { cold noinline nounwind willreturn }
!0 = !{!1, !1, i64 0}
!1 = !{!"flags", !2, i64 0}
!2 = !{!"root"}
define linkonce_odr hidden ptr @late_decode(i32 %%e) noinline nounwind willreturn memory(inaccessiblemem: read) "helix-late-decode" {
  %%z = zext i32 %%e to i64
  %%a = shl nuw nsw i64 %%z, 3
  %%p = inttoptr i64 %%a to ptr
  ret ptr %%p
}''' % (STATE, RECORD)]
FLAG = 'load i8, ptr ' + STATE + ', !tbaa !0'
MARKS = ('load i8, ptr getelementptr inbounds (%s, ptr %s, i64 0, i32 1),'
         ' !tbaa !0' % (RECORD, STATE))
# name -> (loops with a chunk, loops there twice, polls)
want = {}


def slot(n, array, index):
    return '''  %%w%s = zext i32 %s to i64
  %%g%s = getelementptr i32, ptr addrspace(1) %s, i64 %%w%s
  %%s%s = addrspacecast ptr addrspace(1) %%g%s to ptr
''' % (n, index, n, array, n, n, n)


def raw(n):
    return '  %%c%s = load atomic i32, ptr %%s%s unordered, align 4\n' % (n, n)


def barrier(n, flag=''):
    """The object that %cN stands for; ends in block %mN."""
    return '''  %%z%(n)s = zext i32 %%c%(n)s to i64
  %%a%(n)s = shl nuw nsw i64 %%z%(n)s, 3
  %%p%(n)s = inttoptr i64 %%a%(n)s to ptr
%(load)s  %%t%(n)s = icmp eq i8 %(flag)s, 0
  br i1 %%t%(n)s, label %%m%(n)s, label %%b%(n)s
b%(n)s:
  %%q%(n)s = call preserve_mostcc ptr @scalanative_GC_helix_load_barrier(ptr %%p%(n)s, ptr %%s%(n)s)
  br label %%m%(n)s
m%(n)s:
  %%o%(n)s = phi ptr [ %%p%(n)s, %%IN%(n)s ], [ %%q%(n)s, %%b%(n)s ]
''' % {'n': n, 'load': '' if flag else '  %%f%s = %s\n' % (n, FLAG),
       'flag': flag or '%f' + n}


def value(n):
    """%vN is what the object holds, and 7 for null; ends in %nN."""
    return '''  %%y%(n)s = icmp eq ptr %%o%(n)s, null
  br i1 %%y%(n)s, label %%n%(n)s, label %%l%(n)s
l%(n)s:
  %%h%(n)s = getelementptr i64, ptr %%o%(n)s, i64 1
  %%x%(n)s = load i64, ptr %%h%(n)s
  br label %%n%(n)s
n%(n)s:
  %%v%(n)s = phi i64 [ 7, %%m%(n)s ], [ %%x%(n)s, %%l%(n)s ]
''' % {'n': n}


def store(n, ref, marks=''):
    """Puts %ref in slot %sN; ends in block %rN."""
    return '''%(load)s  %%j%(n)s = icmp eq i8 %(marks)s, 0
  br i1 %%j%(n)s, label %%r%(n)s, label %%k%(n)s
k%(n)s:
  call preserve_mostcc void @scalanative_GC_helix_satb_barrier(ptr %%s%(n)s)
  br label %%r%(n)s
r%(n)s:
%(ref)s  store atomic i32 %%e%(n)s, ptr %%s%(n)s unordered, align 4
  %%i%(n)s = ptrtoint ptr %%s%(n)s to i64
  %%u%(n)s = lshr i64 %%i%(n)s, 9
  %%cards%(n)s = load ptr, ptr getelementptr inbounds (%(rec)s, ptr %(st)s, i64 0, i32 10)
  %%card%(n)s = getelementptr i8, ptr %%cards%(n)s, i64 %%u%(n)s
  store atomic i8 1, ptr %%card%(n)s monotonic, align 1
''' % {'n': n, 'rec': RECORD, 'st': STATE, 'ref': ref,
       'load': '' if marks else '  %%d%s = %s\n' % (n, MARKS),
       'marks': marks or '%d' + n}


def encode(n, of):
    return '''  %%ea%(n)s = ptrtoint ptr %%o%(of)s to i64
  %%eb%(n)s = lshr i64 %%ea%(n)s, 3
  %%e%(n)s = trunc i64 %%eb%(n)s to i32
''' % {'n': n, 'of': of}


POLL = '  call void @scalanative_GC_yield()\n'


def function(name, does, body, poll=POLL, phis='', top='', ways='', end='%n',
             total='%sum'):
    """`does`: (chunked, twice) or None if the loop stays as it is."""
    text = '''
define i64 @%s(ptr addrspace(1) %%a, ptr addrspace(1) %%to, i32 %%n) gc "statepoint-example" {
entry:
%s  %%some = icmp sgt i32 %%n, 0
  br i1 %%some, label %%loop, label %%none
none:
  ret i64 0
loop:
  %%i = phi i32 [ 0, %%entry ], [ %%i.next, %%LATCH ]
  %%s = phi i64 [ 1, %%entry ], [ %%sum, %%LATCH ]
%s%s  %%i.next = add nuw nsw i32 %%i, 1
%s  %%more = icmp slt i32 %%i.next, %s
  br i1 %%more, label %%loop, label %%exit
exit:
  ret i64 %s
%s}''' % (name, top, phis, body, poll, end, total, ways)
    # Fill in the blocks that end in front of a join, and the last one.
    block, lines, ends = 'entry', text.split('\n'), {}
    for line in lines:
        label = re.match(r'([\w.]+):$', line)
        if label:
            block = label[1]
        to = re.match(r'  br i1 %t(\w+), label %m\1,', line)
        if to:
            ends['%IN' + to[1]] = '%' + block
        if line.startswith('  br i1 %more,'):
            ends['%LATCH'] = '%' + block
    text = re.sub(r'%IN\w+|%LATCH', lambda m: ends[m[0]], text)
    ll.append(text)
    want[name] = does


def add(*names):
    out, last = '', '%s'
    for k, n in enumerate(names):
        new = '%sum' if n == names[-1] else '%%sum%d' % k
        out += '  %%mul%d = mul i64 %s, 31\n  %s = add i64 %%mul%d, %s\n' % (
            k, last, new, k, n)
        last = new
    return out


read = slot('0', '%a', '%i') + raw('0') + barrier('0') + value('0')
both = (True, True)
function('sum', both, read + add('%v0'))
function('two', both, read + slot('1', '%to', '%i') + raw('1') + barrier('1') +
         value('1') + add('%v0', '%v1'))
# A null needs no test of the flag.
function('null_first', both, '''%s%s  %%null = icmp eq i32 %%c0, 0
  br i1 %%null, label %%skip, label %%take
take:
%s  %%hv = getelementptr i64, ptr %%o0, i64 1
  %%val = load i64, ptr %%hv
  br label %%skip
skip:
  %%v0 = phi i64 [ 7, %%loop ], [ %%val, %%m0 ]
%s''' % (slot('0', '%a', '%i'), raw('0'), barrier('0'), add('%v0')))
# Copies references, and throws at the end of the other array.
copy = (read + '''  %in = icmp ult i32 %i, 4000
  br i1 %in, label %ok, label %oob
ok:
''' + slot('1', '%to', '%i') + store('1', encode('1', '0')) + add('%v0'))
throws = 'oob:\n  call void @throw_oob(i32 %i)\n  unreachable\n'
function('copy', both, copy, ways=throws)
function('clear', (True, False), slot('1', '%a', '%i') +
         store('1', '  %e1 = add i32 0, 0\n') + add('%w1'))
# Other passes load what the next iteration needs behind the poll. The fields
# of the record are read again when the poll moves.
function('flag_behind', both, slot('0', '%a', '%i') + raw('0') +
         barrier('0', '%early') + value('0') + add('%v0'),
         top='  %%early0 = %s\n' % FLAG,
         phis='  %early = phi i8 [ %early0, %entry ], [ %late, %LATCH ]\n',
         poll=POLL + '  %%late = %s\n' % FLAG)
function('marks_behind', both, slot('0', '%a', '%i') + raw('0') + barrier('0') +
         value('0') + slot('1', '%to', '%i') +
         store('1', encode('1', '0'), '%early') + add('%v0'),
         top='  %%early0 = %s\n' % MARKS,
         phis='  %early = phi i8 [ %early0, %entry ], [ %late, %LATCH ]\n',
         poll=POLL + '  %%late = %s\n' % MARKS)
# A test of the flag, or a reference, that is a poll too old if it moves.
function('test_behind', None, slot('0', '%a', '%i') + raw('0') +
         re.sub(r'  %t0 = .*\n', '  %t0 = and i1 %early, %early\n',
                barrier('0', '%early')) + value('0') + add('%v0'),
         top='  %%ef = %s\n  %%early0 = icmp eq i8 %%ef, 0\n' % FLAG,
         phis='  %early = phi i1 [ %early0, %entry ], [ %late, %LATCH ]\n',
         poll=POLL + '  %%lf = %s\n  %%late = icmp eq i8 %%lf, 0\n' % FLAG)
function('reference_behind', None, barrier('0').replace('%c0', '%early') +
         value('0') + add('%v0'),
         top='  %a1 = addrspacecast ptr addrspace(1) %a to ptr\n'
             '  %early0 = load atomic i32, ptr %a1 unordered, align 4\n',
         phis='  %early = phi i32 [ %early0, %entry ], [ %late, %LATCH ]\n'
              '  %s0 = phi ptr [ %a1, %entry ], [ %s9, %LATCH ]\n',
         poll=POLL + slot('9', '%a', '%i.next') +
              '  %late = load atomic i32, ptr %s9 unordered, align 4\n')
# Loop rotation leaves the load and the null check of the next element there.
first = ('  %a1 = addrspacecast ptr addrspace(1) %a to ptr\n'
         '  %early0 = load atomic i32, ptr %a1 unordered, align 4\n')
function('decode_behind', None,
         re.sub(r'  %[zap]0 = .*\n', '', barrier('0')) + value('0') +
         add('%v0'), top=first + '  %d0 = call ptr @late_decode(i32 %early0)\n',
         phis='  %p0 = phi ptr [ %d0, %entry ], [ %d9, %LATCH ]\n'
              '  %s0 = phi ptr [ %a1, %entry ], [ %s9, %LATCH ]\n',
         poll=POLL + slot('9', '%a', '%i.next') + raw('9') +
              '''  %d9 = call ptr @late_decode(i32 %c9)
  %odd = icmp eq ptr %d9, inttoptr (i64 24 to ptr)
  br i1 %odd, label %oob, label %fine
fine:
''', ways='oob:\n  call void @throw_oob(i32 %i)\n  unreachable\n')
# One way through the loop polls, and the other loads a reference.
function('some_paths', None, barrier('0').replace('%c0', '%early') +
         value('0') + add('%v0') + '''  %low = and i32 %i, 3
  %rare = icmp eq i32 %low, 3
  %i9 = add nuw nsw i32 %i, 1
''' + slot('9', '%a', '%i9') + '''  br i1 %rare, label %stop, label %on
on:
''' + raw('9') + '''  br label %end
stop:
  call void @scalanative_GC_yield()
  br label %end
end:
  %late = phi i32 [ %c9, %on ], [ 0, %stop ]
''', top=first, poll='',
         phis='  %early = phi i32 [ %early0, %entry ], [ %late, %LATCH ]\n'
              '  %s0 = phi ptr [ %a1, %entry ], [ %s9, %LATCH ]\n')
# Barriers behind the loop, for what the loop loads behind the poll.
found = '''  %%nn = icmp ne i32 %s, 0
  %%far = icmp ugt i32 %%i, 31
  %%found = and i1 %%nn, %%far
  br i1 %%found, label %%here, label %%go
go:
  %%word = zext i32 %%i to i64
'''


def at_exit(which, flag=''):
    out = 'here:\n' + barrier('0', flag).replace('%c0', which) + value('0')
    return out.replace('%IN0', '%here') + \
        '  %r = add i64 %v0, %s\n  ret i64 %r\n'


function('exit_barrier', None, found % '%early' + add('%word'), top=first,
         poll=POLL + slot('9', '%a', '%i.next') + raw('9'),
         phis='  %early = phi i32 [ %early0, %entry ], [ %c9, %LATCH ]\n'
              '  %s0 = phi ptr [ %a1, %entry ], [ %s9, %LATCH ]\n',
         ways=at_exit('%early'))
# The flag itself is read again behind each poll.
function('exit_flag', (True, False), slot('0', '%a', '%i') + raw('0') +
         found % '%c0' + add('%word'), top='  %%early0 = %s\n' % FLAG,
         poll=POLL + '  %%late = %s\n' % FLAG,
         phis='  %early = phi i8 [ %early0, %entry ], [ %late, %LATCH ]\n',
         ways=at_exit('%c0', '%early'))
# A number that never becomes an address does not hold the poll back.
function('number', (True, False), '''  %null = icmp eq i32 %early, 0
  %word = zext i1 %null to i64
''' + add('%word'), top=first,
         poll=POLL + slot('9', '%a', '%i.next') + raw('9'),
         phis='  %early = phi i32 [ %early0, %entry ], [ %c9, %LATCH ]\n')
# A flag that has become the choice between two constants.
choice = '''  %%lf = %s
  %%lt = icmp eq i8 %%lf, 0
  br i1 %%lt, label %%clear, label %%set
clear:
  br label %%end
set:
  br label %%end
end:
  %%late = phi i1 [ true, %%clear ], [ false, %%set ]
'''
chosen = '  %early = phi i1 [ %early0, %entry ], [ %late, %LATCH ]\n'
function('flag_choice', None, slot('0', '%a', '%i') + raw('0') +
         re.sub(r'  %t0 = .*\n', '  %t0 = and i1 %early, %early\n',
                barrier('0', '%early')) + value('0') + add('%v0'),
         top='  %%ef = %s\n  %%early0 = icmp eq i8 %%ef, 0\n' % FLAG,
         phis=chosen, poll=POLL + choice % FLAG)
function('marks_choice', None, slot('0', '%a', '%i') + raw('0') + barrier('0') +
         value('0') + slot('1', '%to', '%i') +
         re.sub(r'  %j1 = .*\n', '  %j1 = and i1 %early, %early\n',
                store('1', encode('1', '0'), '%early')) + add('%v0'),
         top='  %%ef = %s\n  %%early0 = icmp eq i8 %%ef, 0\n' % MARKS,
         phis=chosen, poll=POLL + choice % MARKS)
# May end at any element.
function('search', None, read + '''  %found = icmp eq i64 %v0, 1500
  br i1 %found, label %here, label %go
go:
''' + add('%v0'), ways='here:\n  %r = zext i32 %i to i64\n  ret i64 %r\n')
function('exit_derived', None, slot('0', '%a', '%i') + raw('0') +
         found % '%c0' + add('%word'),
         top='  %%ef = %s\n  %%early0 = xor i8 %%ef, 1\n' % FLAG,
         phis='  %early = phi i8 [ %early0, %entry ], [ %late, %LATCH ]\n',
         poll=POLL + '  %%lf = %s\n  %%late = xor i8 %%lf, 1\n' % FLAG,
         ways=re.sub(r'  %t0 = .*\n', '  %t0 = icmp eq i8 %early, 1\n',
                     at_exit('%c0', '%early')))
function('calls', None, read + '  call void @real_call()\n' + add('%v0'))
mix = ''.join('''  %%k%d = xor i64 %%%s, %d
  %%x%d = mul i64 %%k%d, 31
''' % (k, 'x%d' % (k - 1) if k > 100 else 'v0', k, k, k)
              for k in range(100, 130))
function('large', (True, False), read + mix + add('%x129'))
function('ten', both, read + add('%v0'), end='10')
function('four', both, read + add('%v0'), end='4')
function('hundred', both, read + add('%v0'), end='100')
function('no_poll', (False, True), read + add('%v0'), poll='')

open(work + '/loops.ll', 'w').write('\n'.join(ll) + '\n')
open(work + '/want.py', 'w').write(repr(want))
open(work + '/driver.c', 'w').write('''#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>

struct { uint8_t moving, marking, pad[2]; uint64_t q[4]; void *p[3]; }
    scalanative_GC_helix_state;
typedef struct { int64_t header, value; } Object;
enum { SLOTS = 4096 };
static Object *space, *from, *to;     // two halves of SLOTS objects each
static uint32_t *array, *other, *old; // `old`: what `other` held at the mark
static uint8_t *logged;
static int polls, since, most, move_on, move_off, mark_on, mark_off;

static void check(int ok, const char *what) {
  if (!ok) { printf("FAIL: %s\\n", what); exit(1); }
}
static uint32_t encode(void *p) { return (uint32_t)((uintptr_t)p >> 3); }
static int is_old(uintptr_t p) {
  return p >= (uintptr_t)from && p < (uintptr_t)(from + SLOTS);
}
static void *forward(uintptr_t p) {
  return is_old(p) ? (void *)(p - (uintptr_t)from + (uintptr_t)to) : (void *)p;
}
static void start_move(void) {
  memcpy(to, from, SLOTS * sizeof(Object));
  for (int i = 0; i < SLOTS; i++) from[i].value = -99999 - i;
  scalanative_GC_helix_state.moving = 1;
}
static void end_move(void) {
  for (int i = 0; i < SLOTS; i++) {
    array[i] = encode(forward((uintptr_t)array[i] << 3));
    other[i] = encode(forward((uintptr_t)other[i] << 3));
  }
  memset(from, 0x55, SLOTS * sizeof(Object));
  scalanative_GC_helix_state.moving = 0;
}
static void start_mark(void) {
  memcpy(old, array, 2 * SLOTS * 4);
  memset(logged, 0, 2 * SLOTS);
  scalanative_GC_helix_state.marking = 1;
}
static void end_mark(void) {
  for (int i = 0; i < 2 * SLOTS; i++)
    check(logged[i] || forward((uintptr_t)old[i] << 3) ==
                           forward((uintptr_t)array[i] << 3),
          "overwritten without a word");
  scalanative_GC_helix_state.marking = 0;
}
void scalanative_GC_yield(void) {
  ++polls;
  since = 0;
  if (polls == move_on) start_move();
  if (polls == move_off) end_move();
  if (polls == mark_on) start_mark();
  if (polls == mark_off) end_mark();
}
// LLVM 16 restores the register of the result in functions that preserve most
// registers, so the barriers get an entry that does this by hand.
#define ENTRY(name, body, first, last) \\
  __asm__(".globl " name "\\n" name ":\\n" \\
          "push %rcx; push %rdx; push %rsi; push %rdi\\n" \\
          "push %r8; push %r9; push %r10; push %r11\\n" \\
          first "; call " body "; " last "\\n" \\
          "pop %r11; pop %r10; pop %r9; pop %r8\\n" \\
          "pop %rdi; pop %rsi; pop %rdx; pop %rcx; ret\\n")
ENTRY("scalanative_GC_helix_load_barrier", "load_barrier", "sub $8, %rsp",
      "add $8, %rsp");
ENTRY("scalanative_GC_helix_satb_barrier", "satb_barrier", "push %rax", "pop %rax");
void *load_barrier(void *p, uint32_t *slot) {
  check(scalanative_GC_helix_state.moving, "barrier while nothing moves");
  if (++since > most) most = since;
  p = forward((uintptr_t)p);
  if (p) *slot = encode(p);
  return p;
}
void satb_barrier(uint32_t *slot) {
  check(scalanative_GC_helix_state.marking, "log while nothing is marked");
  logged[slot - array] = 1;
}
void real_call(void) {}
void throw_oob(int i) { printf("%d out of bounds\\n", i); exit(1); }
DECLARATIONS
static void run(const char *name, int64_t (*f)(uint32_t *, uint32_t *, int),
                int n, const int *when) {
  from = space, to = space + SLOTS;
  for (int i = 0; i < SLOTS; i++) {
    from[i] = (Object){1, i * 3 + n};
    array[i] = i % 11 == 5 ? 0 : encode(&from[(i * 7) % SLOTS]);
    other[i] = i % 13 == 5 ? 0 : encode(&from[(i * 5) % SLOTS]);
  }
  polls = since = most = 0;
  move_on = when[0], move_off = when[1], mark_on = when[2], mark_off = when[3];
  if (move_on == 0) start_move();
  if (mark_on == 0) start_mark();
  long long r = f(array, other, n);
  // What the arrays hold now, wherever the objects are.
  unsigned long long sum = 0;
  for (int i = 0; i < 2 * SLOTS; i++) {
    uintptr_t p = (uintptr_t)array[i] << 3;
    if (scalanative_GC_helix_state.moving) p = (uintptr_t)forward(p);
    sum = sum * 31 + (p ? ((Object *)p)->value : 1);
  }
  if (scalanative_GC_helix_state.marking) end_mark();
  scalanative_GC_helix_state.moving = 0;
  printf("%s %d %d %d %d: %lld %llx polls %d most %d\\n", name, n, when[0],
         when[1], when[2], r, sum, polls, most);
}
int main(void) {
  char *low = mmap(0, 1 << 20, PROT_READ | PROT_WRITE,
                   MAP_PRIVATE | MAP_ANONYMOUS | MAP_32BIT, -1, 0);
  check(low != MAP_FAILED, "mmap");
  space = (Object *)low;
  array = (uint32_t *)(space + 2 * SLOTS);
  other = array + SLOTS;
  old = other + SLOTS;
  logged = (uint8_t *)(old + 2 * SLOTS);
  // One card table for all 32-bit addresses.
  scalanative_GC_helix_state.p[2] =
      mmap(0, 1 << 23, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
  // At which poll to start and to end; 0: before the loop, -1: never.
  static const int When[][4] = {{-1, -1, -1, -1}, {0, -1, 0, -1}, {0, 3, 0, 2},
                                {1, 2, 1, 3},     {2, 9, 1, 2},   {5, -1, 5, -1},
                                {3, 4, -1, -1},   {-1, -1, 4, 6}};
  static const int N[] = {0, 1, 2, 7, 8, 9, 15, 16, 17, 40, 99, 100, 1000, 3999};
RUNS
  return 0;
}
'''.replace('DECLARATIONS', '\n'.join(
    'int64_t %s(uint32_t *, uint32_t *, int);' % n for n in want
)).replace('RUNS', '\n'.join(
    '  for (int w = 0; w < 8; w++) for (int n = 0; n < 14; n++)\n'
    '    run("%s", %s, N[n], When[w]);' % (n, n) for n in want)))
PY
python3 "$WORK_DIR/gen.py" "$WORK_DIR"
"$CLANG" -O1 -c "$WORK_DIR/driver.c" -o "$WORK_DIR/driver.o"

build_and_run() {
  "$CLANG" -O0 -no-pie -Wno-override-module -o "$WORK_DIR/$1.bin" \
    "$WORK_DIR/$1.ll" "$WORK_DIR/driver.o"
  if ! "$WORK_DIR/$1.bin" > "$WORK_DIR/$1.txt"; then
    tail -n 1 "$WORK_DIR/$1.txt" >&2
    echo "FAIL: $1 does not run to its end" >&2
    exit 1
  fi
}
count() {
  sed -n "s/.* $2=\([0-9]*\).*/\1/p" "$WORK_DIR/$1.err" |
    awk '{ n += $1 } END { print n + 0 }'
}

"$OPT" -passes=verify -S "$WORK_DIR/loops.ll" -o "$WORK_DIR/written.ll"
build_and_run written

export GC_HELIX_LOOP_POLL_STRIDE=16
"$OPT" "$WORK_DIR/loops.ll" -o "$WORK_DIR/loops.bc"
ALONE='function(loop-simplify,lcssa,helix-loop-poll,verify)'
# run NAME PASSES [OPTION...]
run() {
  name=$1
  passes=$2
  shift 2
  HELIX_SP_PLUGIN_STATS=1 HELIX_SP_VERIFY=1 "$OPT" -load-pass-plugin="$PLUGIN" \
    -passes="$passes" "$@" -S "$WORK_DIR/loops.bc" -o "$WORK_DIR/$name.ll" \
    2> "$WORK_DIR/$name.err"
  if grep "VERIFY FAIL" "$WORK_DIR/$name.err"; then exit 1; fi
  build_and_run "$name"
}
run alone "$ALONE"
run nameless "$ALONE" -discard-value-names
run o2 'default<O2>'
export HELIX_SP_BARRIER_LOOPS=0
run alone_off "$ALONE"
run o2_off 'default<O2>'
unset HELIX_SP_BARRIER_LOOPS

# An address that the loop makes a number of and keeps, for the next iteration
# or for what follows the loop. Two loops would give it two origins, which the
# steps for safepoints reject.
cat > "$WORK_DIR/numbers.py" << 'PY'
import sys

HEAD = '''target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"
@scalanative_GC_helix_state = external global { i8, i8, i8, i8, i64, i64, i64, i64, ptr, ptr, ptr }
declare void @scalanative_GC_yield()
declare void @real_call()
declare preserve_mostcc ptr @scalanative_GC_helix_load_barrier(ptr, ptr) cold noinline nounwind willreturn memory(inaccessiblemem: readwrite)
define linkonce_odr hidden ptr addrspace(1) @dec(i32 %e) noinline nounwind willreturn memory(inaccessiblemem: read) "helix-late-decode" {
  %z = zext i32 %e to i64
  %a = shl nuw nsw i64 %z, 3
  %p = inttoptr i64 %a to ptr
  %q = addrspacecast ptr %p to ptr addrspace(1)
  ret ptr addrspace(1) %q
}
define linkonce_odr hidden i32 @enc(ptr addrspace(1) %p) noinline nounwind willreturn memory(inaccessiblemem: read) "helix-late-encode" {
  %r = addrspacecast ptr addrspace(1) %p to ptr
  %i = ptrtoint ptr %r to i64
  %s = lshr i64 %i, 3
  %t = trunc i64 %s to i32
  ret i32 %t
}
'''
CALL = '  %e1 = call i32 @enc(ptr addrspace(1) %o)\n'
PLAIN = '''  %e1a = addrspacecast ptr addrspace(1) %o to ptr
  %e1b = ptrtoint ptr %e1a to i64
  %e1c = lshr i64 %e1b, 3
  %e1 = trunc i64 %e1c to i32
'''
POLL = '  call void @scalanative_GC_yield()\n'
KEPT = '  %e = phi i32 [ %e0, %begin ], [ %e1, %lat ]\n'
PREV = '  %prev = phi ptr addrspace(1) [ %init, %begin ], [ %o, %lat ]\n'
AGAIN = '  %e = call i32 @enc(ptr addrspace(1) %prev)\n'
out = [HEAD]


def shift(name, phi, body, latch, after='', front=''):
    """b(i) = previous; previous = a(i)"""
    out.append('''define void @%s(ptr addrspace(1) %%a, ptr addrspace(1) %%b, ptr addrspace(1) %%init, i32 %%n) gc "statepoint-example" {
entry:
  %%e0 = call i32 @enc(ptr addrspace(1) %%init)
  %%some = icmp sgt i32 %%n, 0
  br i1 %%some, label %%begin, label %%none
%sbegin:
  br label %%loop
loop:
  %%i = phi i32 [ 0, %%begin ], [ %%i.next, %%lat ]
%s%s  %%w = zext i32 %%i to i64
  %%gb = getelementptr i32, ptr addrspace(1) %%b, i64 %%w
  %%sb = addrspacecast ptr addrspace(1) %%gb to ptr
  store atomic i32 %%e, ptr %%sb unordered, align 4
  %%ga = getelementptr i32, ptr addrspace(1) %%a, i64 %%w
  %%sa = addrspacecast ptr addrspace(1) %%ga to ptr
  %%x = load atomic i32, ptr %%sa unordered, align 4
  %%p = call ptr addrspace(1) @dec(i32 %%x)
  %%f = load i8, ptr @scalanative_GC_helix_state
  %%t = icmp eq i8 %%f, 0
  br i1 %%t, label %%m, label %%slow
slow:
  %%pr = addrspacecast ptr addrspace(1) %%p to ptr
  %%q = call preserve_mostcc ptr @scalanative_GC_helix_load_barrier(ptr %%pr, ptr %%sa)
  %%qq = addrspacecast ptr %%q to ptr addrspace(1)
  br label %%m
m:
  %%o = phi ptr addrspace(1) [ %%p, %%loop ], [ %%qq, %%slow ]
  %%i.next = add nuw nsw i32 %%i, 1
  %%more = icmp slt i32 %%i.next, %%n
  br i1 %%more, label %%lat, label %%exit
lat:
%s  br label %%loop
exit:
%s  ret void
none:
  ret void
}
''' % (name, front, phi, body, latch, after))


AFTER = '''  %last = phi i32 [ %e, %m ]
  call void @real_call()
  %gz = addrspacecast ptr addrspace(1) %b to ptr
  store atomic i32 %last, ptr %gz unordered, align 4
'''
shift('call_in_front', KEPT, '', CALL + POLL)
shift('call_behind', KEPT, '', POLL + CALL)
shift('plain_behind', KEPT, '', POLL + PLAIN)
# O3 makes two loops of this one when it is in its caller.
shift('kept_after', PREV, AGAIN, POLL, AFTER)
out[-1] = out[-1].replace('define void', 'define internal void') + '''
define void @caller(ptr addrspace(1) %a, ptr addrspace(1) %b, ptr addrspace(1) %init, i32 %n) gc "statepoint-example" {
  call void @kept_after(ptr addrspace(1) %a, ptr addrspace(1) %b, ptr addrspace(1) %init, i32 %n)
  ret void
}
'''
open(sys.argv[1], 'w').write('\n'.join(out))
# Only the loop in front of this one has a poll.
out = [HEAD]
shift('no_poll', PREV, AGAIN, '', AFTER, '''begin.front:
  br label %front
front:
  %fi = phi i32 [ 0, %begin.front ], [ %fi.next, %front ]
  %fw = zext i32 %fi to i64
  %fg = getelementptr i32, ptr addrspace(1) %b, i64 %fw
  store i32 0, ptr addrspace(1) %fg
  call void @scalanative_GC_yield()
  %fi.next = add nuw nsw i32 %fi, 1
  %fmore = icmp slt i32 %fi.next, %n
  br i1 %fmore, label %front, label %begin
''')
out[-1] = out[-1].replace('br i1 %some, label %begin,',
                          'br i1 %some, label %begin.front,')
open(sys.argv[2], 'w').write('\n'.join(out))
# go(i, j) = if (j < 3) { b(i + j) = a(i + j); go(i, j + 1) }
#            else if (i < n) go(i + 1, 0)
# This is one loop in another, and the poll is in the inner one. O2 can make
# one loop of the two.
out = [HEAD, '''define void @again(ptr addrspace(1) %a, ptr addrspace(1) %b, i32 %n) gc "statepoint-example" {
entry:
  br label %loop
loop:
  %i = phi i32 [ 0, %entry ], [ %i, %stored ], [ %i.next, %row ]
  %j = phi i32 [ 0, %entry ], [ %j.next, %stored ], [ 0, %row ]
  call void @scalanative_GC_yield()
  %in = icmp slt i32 %j, 3
  br i1 %in, label %copy, label %end
copy:
  %k = add i32 %i, %j
  %w = sext i32 %k to i64
  %ga = getelementptr i32, ptr addrspace(1) %a, i64 %w
  %sa = addrspacecast ptr addrspace(1) %ga to ptr
  %x = load atomic i32, ptr %sa unordered, align 4
  %p = call ptr addrspace(1) @dec(i32 %x)
  %f = load i8, ptr @scalanative_GC_helix_state
  %t = icmp eq i8 %f, 0
  br i1 %t, label %m, label %slow
slow:
  %pr = addrspacecast ptr addrspace(1) %p to ptr
  %q = call preserve_mostcc ptr @scalanative_GC_helix_load_barrier(ptr %pr, ptr %sa)
  %qq = addrspacecast ptr %q to ptr addrspace(1)
  br label %m
m:
  %o = phi ptr addrspace(1) [ %p, %copy ], [ %qq, %slow ]
  %e = call i32 @enc(ptr addrspace(1) %o)
  %gb = getelementptr i32, ptr addrspace(1) %b, i64 %w
  %sb = addrspacecast ptr addrspace(1) %gb to ptr
  store atomic i32 %e, ptr %sb unordered, align 4
  br label %stored
stored:
  %j.next = add nuw nsw i32 %j, 1
  br label %loop
end:
  %i.next = add nuw nsw i32 %i, 1
  %more = icmp slt i32 %i.next, %n
  br i1 %more, label %row, label %exit
row:
  br label %loop
exit:
  ret void
}
''']
open(sys.argv[3], 'w').write('\n'.join(out))
PY
python3 "$WORK_DIR/numbers.py" "$WORK_DIR/numbers.ll" "$WORK_DIR/chunks.ll" \
  "$WORK_DIR/again.ll"
"$OPT" -load-pass-plugin="$PLUGIN" -passes="$ALONE" -S "$WORK_DIR/again.ll" \
  -o "$WORK_DIR/again.out.ll"
if grep "helix.poll" "$WORK_DIR/again.out.ll" ||
  ! grep -q "call void @scalanative_GC_yield" "$WORK_DIR/again.out.ll"; then
  echo "FAIL: the loop around another one has no poll left" >&2
  exit 1
fi
for passes in "$ALONE" 'default<O2>' 'default<O3>'; do
  HELIX_SP_PLUGIN_STATS=1 HELIX_SP_VERIFY=1 "$OPT" \
    -load-pass-plugin="$PLUGIN" -passes="$passes" -S "$WORK_DIR/numbers.ll" \
    -o "$WORK_DIR/numbers.out.ll" 2> "$WORK_DIR/numbers.err"
  if grep "VERIFY FAIL" "$WORK_DIR/numbers.err"; then exit 1; fi
  if grep "helix.poll" "$WORK_DIR/numbers.out.ll"; then
    echo "FAIL: a loop that keeps an address as a number has chunks" >&2
    exit 1
  fi
  # O3 can make two loops of the other one without this step too.
  if [ "$passes" = 'default<O3>' ]; then continue; fi
  "$OPT" -load-pass-plugin="$PLUGIN" -passes="$passes" -S \
    "$WORK_DIR/chunks.ll" -o "$WORK_DIR/chunks.out.ll"
  if ! grep -q "helix.poll" "$WORK_DIR/chunks.out.ll"; then
    echo "FAIL: the loop in front has no chunks" >&2
    exit 1
  fi
done

cat > "$WORK_DIR/check.py" << 'PY'
import re
import sys

work = sys.argv[1]
want = eval(open(work + '/want.py').read())


def output(name):
    out = {}
    for line in open('%s/%s.txt' % (work, name)):
        m = re.match(r'(\w+) (.*): (.*) polls (\d+) most (\d+)$', line)
        case = (m[1],) + tuple(map(int, m[2].split()))
        out[case] = (m[3], int(m[4]), int(m[5]))
    return out


def fail(*what):
    sys.exit('FAIL: ' + ' '.join(map(str, what)))


written = output('written')
if len(written) != len(want) * 8 * 14:
    fail(len(written), 'lines')
# In these, no address goes through a barrier in the loop.
no_barrier = ('clear', 'exit_barrier', 'exit_flag', 'exit_derived', 'number')
for name in ('alone', 'nameless', 'o2', 'alone_off', 'o2_off'):
    got = output(name)
    off = name.endswith('_off')
    if got.keys() != written.keys():
        fail(name, 'is not complete')
    for case, (result, polls, most) in got.items():
        fn, n, on, end, mark = case
        result0, polls0, most0 = written[case]
        if result != result0:
            fail(name, case, result, 'but was', result0)
        # One iteration at a time while objects move.
        if fn != 'no_poll' and fn not in no_barrier and \
                polls0 > 10 and most > most0:
            fail(name, case, most, 'references without a poll')
        chunked = want[fn] and want[fn][0]
        if off and fn not in no_barrier or not chunked:
            if polls != polls0 and name != 'o2' and \
                    (name != 'o2_off' or fn not in no_barrier):
                fail(name, case, polls, 'polls, not', polls0)
        elif on == -1 and polls0 > 16 and not off and polls > polls0 // 16 + 1:
            fail(name, case, polls, 'polls in', polls0, 'iterations')
        elif on == 0 and end == -1 and polls0 > 16 and not off and \
                fn not in no_barrier and polls < polls0 - 1:
            fail(name, case, polls, 'polls while objects move, not', polls0)
    # A loop that is there twice asks once a chunk; the first one never does.
    text = open('%s/%s.ll' % (work, name)).read()
    if name in ('alone', 'nameless'):
        for fn, does in want.items():
            body = re.search(r'\ndefine i64 @%s\(.*?\n}' % fn, text, re.S)[0]
            asks = len(re.findall(r'load i8, ptr @scalanative_GC_helix_state\b',
                                  body))
            if does and does[1] and asks != 1:
                fail(name, fn, 'asks in', asks, 'places')
PY
python3 "$WORK_DIR/check.py" "$WORK_DIR"

# O2 unrolls `four`, and turns some of the loops that stay into better ones.
TWICE=$(python3 -c "import sys; w = eval(open(sys.argv[1]).read())
print(sum(1 for n, d in w.items() if d and d[1] and n != 'four'))" \
  "$WORK_DIR/want.py")
if [ "$(count o2 barrier_loops)" -lt "$TWICE" ] ||
  [ "$(count o2_off barrier_loops)" -ne 0 ]; then
  echo "FAIL: $(count o2 barrier_loops) of $TWICE loops are there twice," \
    "$(count o2_off barrier_loops) with the step off" >&2
  exit 1
fi
echo "PASS: barrier loops (LLVM $LLVM_MAJOR)"

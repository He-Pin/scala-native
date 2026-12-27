#!/usr/bin/env sh
# SPDX-License-Identifier: Apache-2.0
#
# Copyright 2026 Scala Native Contributors
#
# The statepoint plugin in the link-time pipelines. A module that reaches them
# has the late compressed-reference helpers as imported or merged definitions,
# which the pipeline would drop or change before the statepoint pass runs, and
# loops that went through the compile-time half already. Checks that in the
# ThinLTO and the full LTO pipeline the statepoint pass runs once, loops are
# still strip-mined and vectorized, the helpers are still inlined, and the
# result of the loop is unchanged.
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

cat > "$WORK_DIR/linked.ll" << 'EOF'
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-f80:128-n8:16:32:64-S128"
target triple = "x86_64-pc-linux-gnu"

%state = type { i8, i8, i8, i8, i64, i64, i64, i64, ptr, ptr, ptr }
@scalanative_GC_helix_state = external global %state
; The poll stays a call into the C runtime, which is no part of the link-time
; optimization.
declare void @scalanative_GC_yield() "helix-poll-flag"="stop_threads" "helix-poll-flag-bits"="8"

; A helper whose prevailing copy is in another module.
define available_externally hidden ptr addrspace(1) @helix_late_decode(i32 %e) #1 {
entry:
  %z = zext i32 %e to i64
  %s = shl i64 %z, 3
  %bp = getelementptr %state, ptr @scalanative_GC_helix_state, i32 0, i32 6
  %b = load i64, ptr %bp, align 8, !invariant.load !0
  %a = add i64 %b, %s
  %nz = icmp ne i32 %e, 0
  %m = sext i1 %nz to i64
  %r = and i64 %a, %m
  %raw = inttoptr i64 %r to ptr
  %p = addrspacecast ptr %raw to ptr addrspace(1)
  ret ptr addrspace(1) %p
}

define i64 @sum(ptr addrspace(1) %a, i64 %n) gc "statepoint-example" {
entry:
  call void @scalanative_GC_yield()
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

define ptr addrspace(1) @field(ptr addrspace(1) %o) gc "statepoint-example" {
entry:
  %slot = addrspacecast ptr addrspace(1) %o to ptr
  %e = load i32, ptr %slot, align 4
  call void @scalanative_GC_yield()
  %p = call ptr addrspace(1) @helix_late_decode(i32 %e)
  ret ptr addrspace(1) %p
}

; A stack slot behind the poll stays a slot of the frame.
declare void @use(ptr) "gc-leaf-function"
define void @slot() gc "statepoint-example" {
entry:
  call void @scalanative_GC_yield()
  %s = alloca i64, align 8
  call void @use(ptr %s)
  ret void
}

; An imported function that calls a helper this module has no body of.
declare hidden i32 @helix_late_encode(ptr addrspace(1)) #2
define i32 @elsewhere(ptr addrspace(1) %o) gc "statepoint-example" {
entry:
  %e = call i32 @helix_late_encode(ptr addrspace(1) %o)
  ret i32 %e
}

attributes #1 = { noinline nounwind willreturn memory(inaccessiblemem: read) "helix-late-decode" }
attributes #2 = { noinline nounwind willreturn memory(inaccessiblemem: read) "helix-late-encode" }
!0 = !{}
EOF

# A full link merges the definitions and makes them internal.
sed 's/^define available_externally hidden /define internal /' \
  "$WORK_DIR/linked.ll" > "$WORK_DIR/merged.ll"
sed 's/^define available_externally hidden /define linkonce_odr hidden /' \
  "$WORK_DIR/linked.ll" > "$WORK_DIR/written.ll"

cat > "$WORK_DIR/driver.c" << 'EOF'
#include <stdio.h>
#include <stdlib.h>

unsigned char stop_threads = 1;
struct {
    unsigned char flags[4];
    long words[4];
    void *ptrs[3];
} scalanative_GC_helix_state;
static long polls;

void slow_yield(void) { polls++; }
/* What the other modules of the program link against. */
void scalanative_GC_yield(void) {
    if (stop_threads) slow_yield();
}
void *helix_late_decode(unsigned e) { return (void *)(long)e; }
unsigned helix_late_encode(void *p) { return (unsigned)(long)p; }
void use(void *p) { (void)p; }

long sum(long *a, long n);

int main(void) {
    static const long sizes[] = {0, 1, 63, 1024, 1025, 100000};
    for (unsigned k = 0; k < sizeof(sizes) / sizeof(sizes[0]); k++) {
        long n = sizes[k];
        long *a = malloc((n + 1) * sizeof(long));
        for (long i = 0; i < n; i++) a[i] = i * 7 + 3;
        polls = 0;
        long r = sum(a, n);
        printf("%ld %ld %ld\n", n, r, polls);
        free(a);
    }
    return 0;
}
EOF

build_and_run() { # <name> <module.ll>
  "$CLANG" -O1 -no-pie -Wno-override-module -o "$WORK_DIR/$1.bin" "$2" "$WORK_DIR/driver.c"
  "$WORK_DIR/$1.bin" > "$WORK_DIR/$1.txt"
}

run_pipeline() { # <name> <pipeline> <module> [ENV=VAL]
  env HELIX_SP_PLUGIN_STATS=1 ${4:-HELIX_SP_UNUSED=1} "$OPT" \
    -load-pass-plugin="$PLUGIN" -passes="$2" -S "$WORK_DIR/$3.ll" \
    -o "$WORK_DIR/$1.ll" 2> "$WORK_DIR/$1.err"
  "$OPT" -passes=verify -disable-output "$WORK_DIR/$1.ll"
}

# Without the plugin: one poll for every iteration.
"$OPT" -passes='default<O2>' -S "$WORK_DIR/linked.ll" -o "$WORK_DIR/base.ll"
build_and_run base "$WORK_DIR/base.ll"

run_pipeline thin 'thinlto<O2>' linked
build_and_run thin "$WORK_DIR/thin.ll"
run_pipeline full 'lto<O2>' merged
build_and_run full "$WORK_DIR/full.ll"
# What a link gets: the compile-time half has run, without the plugin.
"$OPT" -passes='thinlto-pre-link<O2>' -S "$WORK_DIR/written.ll" |
  sed 's/^define linkonce_odr hidden /define available_externally hidden /' \
    > "$WORK_DIR/linked2.ll"
"$OPT" -passes='lto-pre-link<O2>' -S "$WORK_DIR/written.ll" |
  sed 's/^define linkonce_odr hidden /define internal /' \
    > "$WORK_DIR/merged2.ll"
run_pipeline thin2 'thinlto<O2>' linked2
build_and_run thin2 "$WORK_DIR/thin2.ll"
run_pipeline full2 'lto<O2>' merged2
build_and_run full2 "$WORK_DIR/full2.ll"
# The helper before the statepoint pass: made internal by the link, it would get
# another calling convention and weaker memory effects from the pipeline.
"$OPT" -load-pass-plugin="$PLUGIN" -passes='lto<O2>' -print-after-all \
  -filter-print-funcs=helix_late_decode -disable-output \
  "$WORK_DIR/merged2.ll" 2> "$WORK_DIR/helper.txt"
run_pipeline o2 'default<O2>' linked
build_and_run o2 "$WORK_DIR/o2.ll"
run_pipeline off 'thinlto<O2>' linked GC_HELIX_LOOP_POLL_STRIDE=0
build_and_run off "$WORK_DIR/off.ll"
run_pipeline o0 'default<O0>' linked

cat > "$WORK_DIR/check.py" << 'EOF'
import re
import sys

work = sys.argv[1]


def fail(msg):
    print('FAIL: ' + msg)
    sys.exit(1)


def text(name):
    return open('%s/%s' % (work, name)).read()


def results(name):
    out = {}
    for line in text(name + '.txt').splitlines():
        n, value, polls = line.split()
        out[int(n)] = (int(value), int(polls))
    return out


def stats(name):
    lines = [l for l in text(name + '.err').splitlines()
             if '[HelixStatepointPlugin]' in l]
    if len(lines) != 1:
        fail('%s: the statepoint pass ran %d times' % (name, len(lines)))
    return dict(kv.split('=', 1) for kv in lines[0].split() if '=' in kv)


def function(ir, name):
    m = re.search(r'^define [^\n]*@%s\(.*?^}' % name, ir, re.S | re.M)
    if not m:
        fail('no function ' + name)
    return m.group(0)


base = results('base')
for n, (value, polls) in base.items():
    if polls != n + 1:
        fail('base: %d polls for %d elements' % (polls, n))

for name in ('thin', 'full', 'thin2', 'full2', 'o2'):
    ir = text(name + '.ll')
    st = stats(name)
    if int(st['statepoints']) < 2 or 'gc.statepoint' not in ir:
        fail(name + ': no statepoints')
    if st['loop_polls_strip_mined'] != '1':
        fail(name + ': the loop was not strip-mined')
    if int(st['polls_inlined']) < 4:
        fail(name + ': a poll was not inlined')
    if not re.search(r'<\d+ x i64>', function(ir, 'sum')):
        fail(name + ': the loop was not vectorized')
    if st['late_helpers_inlined'] != '1':
        fail(name + ': the helper was not inlined')
    if st['late_helper_calls_left'] != '1':
        fail(name + ': the call without a body is gone')
    if re.search(r'call[^\n]*@helix_late_decode', ir):
        fail(name + ': a helper call is left')
    # The reference read before the poll is a root of it, not its compressed form.
    if 'gc.relocate' not in function(ir, 'field'):
        fail(name + ': the decoded reference is not relocated')
    if 'alloca' not in function(ir, 'slot').split('br ')[0]:
        fail(name + ': a stack slot left the entry block')
    got = results(name)
    for n, (value, polls) in base.items():
        if got[n][0] != value:
            fail('%s: sum(%d) = %d, expected %d' % (name, n, got[n][0], value))
        # The entry poll, then one for every chunk, of 16 elements or more.
        if not 1 <= got[n][1] <= 2 + n // 16:
            fail('%s: %d polls for %d elements' % (name, got[n][1], n))

helper = [l for l in text('helper.txt').splitlines()
          if l.startswith('define ') and '@helix_late_decode(' in l]
if len(helper) < 5:
    fail('full: the helper was not printed')
if any('fastcc' in l for l in helper) or 'memory(none)' in text('helper.txt'):
    fail('full: the pipeline changed the helper')

# Strip-mining turned off: one poll for every iteration.
st = stats('off')
if st['loop_polls_strip_mined'] != '0':
    fail('off: the loop was strip-mined')
if results('off') != base:
    fail('off: results differ')
if st['late_helpers_inlined'] != '1':
    fail('off: the helper was not inlined')

# No optimization: the helper is still inlined.
st = stats('o0')
if st['late_helpers_inlined'] != '1':
    fail('o0: the helper was not inlined')

print('OK')
EOF

python3 "$WORK_DIR/check.py" "$WORK_DIR"

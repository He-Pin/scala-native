#!/usr/bin/env sh
# SPDX-License-Identifier: Apache-2.0
#
# Copyright 2026 Scala Native Contributors
#
# A raw stack slot can hold a reference across a safepoint, as the `expected`
# operand of a compare-and-swap loop does. Checks which slot words the
# statepoint plugin reports, in the IR and in the emitted stack map, also
# after the optimizer plugin.
set -eu

SCRIPT_DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
LLVM_BIN="${LLVM_BIN:-/usr/lib/llvm-16/bin}"
LLVM_MAJOR="${LLVM_MAJOR:-16}"
OPT="$LLVM_BIN/opt"
LLC="$LLVM_BIN/llc"
READOBJ="$LLVM_BIN/llvm-readobj"

for tool in "$OPT" "$LLC" "$READOBJ"; do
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

OPTIMIZER="${2:-}"
if [ -z "$OPTIMIZER" ]; then
  BUILD_OUT=$(sh "$SCRIPT_DIR/build.sh" --target optimizer --llvm-major "$LLVM_MAJOR")
  OPTIMIZER=$(printf '%s\n' "$BUILD_OUT" | tail -n 1)
fi
if [ ! -f "$OPTIMIZER" ]; then
  echo "error: plugin not found at $OPTIMIZER" >&2
  exit 1
fi

WORK_DIR=$(mktemp -d)
trap 'rm -rf "$WORK_DIR"' EXIT

cat > "$WORK_DIR/slots.ll" << 'EOF'
target triple = "x86_64-pc-linux-gnu"

declare void @scalanative_GC_yield()
declare i1 @cas(ptr, ptr nocapture, ptr addrspace(1)) "gc-leaf-function"
declare void @first()
declare void @second()
declare void @third()
declare void @fill(ptr nocapture)
declare void @keep(ptr)
declare void @scalanative_helix_push_stack_roots(ptr, ptr, i64) "gc-leaf-function"
declare i32 @personality(...)
declare void @llvm.memcpy.p0.p0.i64(ptr, ptr, i64, i1)

; The runtime writes the reference it found into the slot. The loop reads it
; back behind the poll.
define ptr addrspace(1) @cas_loop(ptr %head) gc "statepoint-example" {
entry:
  %slot = alloca ptr, align 8
  store ptr null, ptr %slot
  call void @first()
  br label %loop
loop:
  %ok = call i1 @cas(ptr %head, ptr %slot, ptr addrspace(1) null)
  br i1 %ok, label %done, label %retry
retry:
  call void @scalanative_GC_yield()
  br label %loop
done:
  %raw = load ptr, ptr %slot
  %obj = addrspacecast ptr %raw to ptr addrspace(1)
  call void @second()
  ret ptr addrspace(1) %obj
}

; A callee may keep the address, and may write to the slot at any later call.
define void @captured() gc "statepoint-example" {
entry:
  %slot = alloca { i64, ptr, i32, [2 x ptr] }, align 8
  call void @first()
  call void @keep(ptr %slot)
  call void @second()
  ret void
}

; A callee may only write to the slot while it runs.
define ptr @not_captured() gc "statepoint-example" {
entry:
  %slot = alloca ptr, align 8
  call void @fill(ptr %slot)
  call void @first()
  %v = load ptr, ptr %slot
  call void @second()
  ret ptr %v
}

; Nothing declares the slot to hold a pointer, but the function stores one.
define ptr @stored_in_bytes(ptr addrspace(1) %o, i64 %i) gc "statepoint-example" {
entry:
  %buf = alloca [32 x i8], align 8
  call void @first()
  %raw = addrspacecast ptr addrspace(1) %o to ptr
  %word = getelementptr i8, ptr %buf, i64 16
  store volatile ptr %raw, ptr %word
  call void @second()
  %any = getelementptr i64, ptr %buf, i64 %i
  %v = load ptr, ptr %any
  ret ptr %v
}

; Nothing that could be a reference.
define double @numbers(double %d, i32 %n, i64 %i) gc "statepoint-example" {
entry:
  %slot = alloca [4 x i64], align 8
  %at = getelementptr i64, ptr %slot, i64 %i
  store volatile double %d, ptr %at
  store volatile i32 %n, ptr %at
  store volatile i64 7, ptr %at
  call void @first()
  %v = load volatile double, ptr %at
  ret double %v
}

; Bytes, with a callee behind them.
define void @bytes_of_callee(ptr %out) gc "statepoint-example" {
entry:
  %from = alloca [16 x i8], align 8
  call void @fill(ptr %from)
  call void @first()
  %half = getelementptr i8, ptr %from, i64 8
  call void @llvm.memcpy.p0.p0.i64(ptr %out, ptr %half, i64 8, i1 false)
  ret void
}

; A slot that is too weakly aligned for a reference.
define void @unaligned() gc "statepoint-example" {
entry:
  %slot = alloca [16 x i8], align 4
  call void @keep(ptr %slot)
  call void @first()
  ret void
}

; The exchange leaves null, but takes what was there before the call.
define ptr @exchanged(i64 %bits) gc "statepoint-example" {
entry:
  %slot = alloca i64, align 8
  store i64 %bits, ptr %slot
  call void @first()
  %v = atomicrmw xchg ptr %slot, ptr null monotonic
  call void @second()
  ret ptr %v
}

; The runtime updates the registered field itself.
define void @registered(ptr addrspace(1) %o) gc "statepoint-example" {
entry:
  %obj = alloca { i64, ptr, ptr }, align 8
  %frame = alloca { i64, i64, i64 }, align 8
  %list = alloca [1 x ptr], align 8
  %field = getelementptr { i64, ptr, ptr }, ptr %obj, i32 0, i32 1
  store ptr null, ptr %field
  store ptr %field, ptr %list
  call void @scalanative_helix_push_stack_roots(ptr %frame, ptr %list, i64 1)
  %raw = addrspacecast ptr addrspace(1) %o to ptr
  store ptr %raw, ptr %field
  call void @keep(ptr %obj)
  ret void
}

; The slot is read on the unwind path only.
define ptr @unwound() gc "statepoint-example" personality ptr @personality {
entry:
  %slot = alloca ptr, align 8
  call void @fill(ptr %slot)
  invoke void @first() to label %ok unwind label %bad
ok:
  call void @second()
  ret ptr null
bad:
  %lp = landingpad { ptr, i32 } cleanup
  %v = load ptr, ptr %slot
  call void @third()
  ret ptr %v
}

; A run of words is one entry, however long it is.
define void @large() gc "statepoint-example" {
entry:
  %slot = alloca ptr, i64 100, align 8
  call void @keep(ptr %slot)
  ret void
}

; The number that is copied may be a reference, and nothing says which word it
; is in.
define void @copied_by_index(ptr %from, i64 %i, i64 %j) gc "statepoint-example" {
entry:
  %slot = alloca { i64, [3 x ptr] }, align 8
  %word = getelementptr i64, ptr %slot, i64 %i
  %bits = load i64, ptr %from
  store i64 %bits, ptr %word
  call void @first()
  %other = getelementptr i64, ptr %slot, i64 %j
  %back = load i64, ptr %other
  store i64 %back, ptr %from
  ret void
}

; One of two slots is written (volatile, so that both stay in memory).
define ptr @selected(i1 %c, i64 %bits) gc "statepoint-example" {
entry:
  %a = alloca ptr, align 8
  %b = alloca ptr, align 8
  %slot = select i1 %c, ptr %a, ptr %b
  store volatile i64 %bits, ptr %slot
  call void @first()
  %v = load ptr, ptr %a
  %w = load ptr, ptr %b
  %p = select i1 %c, ptr %v, ptr %w
  ret ptr %p
}

; Nothing declares or stores a pointer, but the bytes come from a slot that has
; one, and are read as one.
define ptr @copied_slot(i1 %c) gc "statepoint-example" {
entry:
  %from = alloca { i64, ptr }, align 8
  %to = alloca [16 x i8], align 8
  call void @keep(ptr %from)
  call void @llvm.memcpy.p0.p0.i64(ptr %to, ptr %from, i64 16, i1 false)
  call void @first()
  %word = getelementptr i8, ptr %to, i64 8
  %v = load ptr, ptr %word
  ret ptr %v
}

; The address is behind arithmetic.
define void @address_as_number(ptr addrspace(1) %o) gc "statepoint-example" {
entry:
  %slot = alloca [2 x i64], align 8
  %raw = addrspacecast ptr addrspace(1) %o to ptr
  %bits = ptrtoint ptr %raw to i64
  %tagged = or i64 %bits, 1
  store i64 %tagged, ptr %slot
  call void @keep(ptr %slot)
  ret void
}

; mem2reg can't promote the slot of a reference: it is listed like any other,
; and the function keeps its stack map.
define ptr addrspace(1) @kept_in_memory(ptr addrspace(1) %o) gc "statepoint-example" {
entry:
  %slot = alloca ptr addrspace(1), align 8
  store ptr addrspace(1) %o, ptr %slot
  call void @keep(ptr %slot)
  %v = load ptr addrspace(1), ptr %slot
  ret ptr addrspace(1) %v
}
EOF

# Many short runs become one: every other word, from word 0 to word 34.
{
  echo 'define i64 @many_runs(i64 %bits, i64 %i) gc "statepoint-example" {'
  echo 'entry:'
  echo '  %slot = alloca [40 x i64], align 8'
  for word in 0 2 4 6 8 10 12 14 16 18 20 22 24 26 28 30 32 34; do
    echo "  %w$word = getelementptr i64, ptr %slot, i64 $word"
    echo "  store volatile i64 %bits, ptr %w$word"
  done
  echo '  call void @first()'
  echo '  %at = getelementptr i64, ptr %slot, i64 %i'
  echo '  %v = load i64, ptr %at'
  echo '  ret i64 %v'
  echo '}'
} >> "$WORK_DIR/slots.ll"

cat > "$WORK_DIR/check.py" << 'EOF'
import re
import sys

ir, stackmap = (open(p).read() for p in sys.argv[1:3])
bodies = dict(re.findall(r'^define [^\n]*?@(\w+)\((.*?)^}', ir, re.M | re.S))

# function -> {callee: number of slot words}
want = {
    'cas_loop': {'first': 0, 'scalanative_GC_yield': 1, 'second': 0},
    'captured': {'first': 0, 'keep': 5, 'second': 5},
    'not_captured': {'fill': 1, 'first': 1, 'second': 0},
    'stored_in_bytes': {'first': 0, 'second': 1},
    'numbers': {'first': 0},
    'bytes_of_callee': {'fill': 2, 'first': 2},
    'unaligned': {'keep': 0, 'first': 0},
    'exchanged': {'first': 1, 'second': 0},
    'registered': {'keep': None},
    'unwound': {'fill': 1, 'first': 1, 'second': 0, 'third': 0},
    'large': {'keep': 100},
    'many_runs': {'first': 35},
    'copied_by_index': {'first': 4},
    'selected': {'first': 2},
    'copied_slot': {'first': None},
    'address_as_number': {'keep': None},
    'kept_in_memory': {'keep': 1},
}
listed = 0
for name, calls in want.items():
    got = {}
    for line in bodies[name].splitlines():
        m = re.search(r'gc\.statepoint.*?elementtype\([^@]*\) @(\w+)', line)
        if not m:
            continue
        deopt = re.search(r'"deopt"\(([^)]*)\)', line)
        runs = re.findall(r'ptr %[\w.]+, i64 (\d+), i64 (\d+)',
                          deopt[1]) if deopt else []
        words = [int(o) + 8 * i for o, n in runs for i in range(int(n))]
        got[m[1]] = words
        listed += len(words)
    for callee, count in calls.items():
        if callee not in got:
            sys.exit(f'{name}: no statepoint for {callee}')
        if count is not None and len(got[callee]) != count:
            sys.exit(f'{name}: {callee} lists {got[callee]}, not {count} words')
    if name == 'stored_in_bytes' and got['second'] != [16]:
        sys.exit(f'{name}: offsets {got["second"]}')
    if name == 'registered':
        text = re.search(r'"deopt"\(([^)]*)\)', bodies[name])
        if text and '%obj, i64 8' in text[1]:
            sys.exit(f'{name}: the registered field is listed')
    if name == 'large' and got['keep'] != list(range(0, 800, 8)):
        sys.exit(f'{name}: offsets {got["keep"]}')
    if name == 'address_as_number' and 0 not in got['keep']:
        sys.exit(f'{name}: offsets {got["keep"]}')
    # The optimizer may leave one of the two slots.
    if name == 'copied_slot' and 8 not in got['first']:
        sys.exit(f'{name}: offsets {got["first"]}')

# A slot address, an offset and a number of words, right behind the header.
seen = 0
for record in stackmap.split('Record ID:')[1:]:
    locs = re.findall(r'#\d+: (\w+) ([^,\n]*)', record)
    deopt = int(locs[2][1])
    for i in range(0, deopt, 3):
        slot, offset, count = locs[3 + i:6 + i]
        if (slot[0], offset[0], count[0]) != ('Direct', 'Constant', 'Constant'):
            sys.exit(f'stack map: unexpected {slot} {offset} {count}')
        seen += int(count[1])
if seen != listed:
    sys.exit(f'stack map: {seen} words, the IR lists {listed}')
print('OK')
EOF

# check <name> <opt options>
check() {
  out="$WORK_DIR/$1"
  shift
  "$OPT" "$@" -S "$WORK_DIR/slots.ll" -o "$out.ll"
  "$OPT" -passes=verify -disable-output "$out.ll"
  "$LLC" -O2 -filetype=obj "$out.ll" -o "$out.o"
  "$READOBJ" --stackmap "$out.o" > "$out.stackmap"
  python3 "$WORK_DIR/check.py" "$out.ll" "$out.stackmap"
}

for level in O0 O2 O3; do
  check "plain-$level" -load-pass-plugin="$PLUGIN" -passes="default<$level>"
done
check optimizer -load-pass-plugin="$PLUGIN" -load-pass-plugin="$OPTIMIZER" \
  -passes='default<O2>'

echo "raw stack slots: OK"

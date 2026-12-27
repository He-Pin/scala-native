#!/usr/bin/env sh
# SPDX-License-Identifier: Apache-2.0
#
# Copyright 2026 Scala Native Contributors
#
# Null tests of decoded references and stores of references that were just read
# (HelixDecodeFold.h): the paths get shorter, what they compute stays the same,
# and no safepoint sees the sum of a null reference.
set -eu

SCRIPT_DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
LLVM_BIN="${LLVM_BIN:-/usr/lib/llvm-16/bin}"
LLVM_MAJOR="${LLVM_MAJOR:-16}"
OPT="$LLVM_BIN/opt"
LLC="$LLVM_BIN/llc"

if [ ! -x "$OPT" ]; then
  echo "error: opt not found at $OPT" >&2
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
[ -n "${KEEP_WORK_DIR:-}" ] || trap 'rm -rf "$WORK_DIR"' EXIT
[ -z "${KEEP_WORK_DIR:-}" ] || echo "work dir: $WORK_DIR" >&2
LLI="$LLVM_BIN/lli"

# A heap of 4 nodes { i32 next, i32 value } of 8 bytes. A compressed reference
# is the distance from the base in units of 8 bytes. The slow path of the load
# barrier returns the copy of a node that lies 4 nodes further, and heals the
# slot; null stays null.
cat > "$WORK_DIR/prelude.ll" << 'EOF_PRELUDE'
target triple = "x86_64-pc-linux-gnu"

%state = type { i8, i8, i8, i8, i64, i64, i64, i64, ptr, ptr, ptr }
%node = type { i32, i32 }
@scalanative_GC_helix_state = global %state zeroinitializer
@heap = global [16 x %node] zeroinitializer, align 8

declare i32 @__gxx_personality_v0(...)
declare void @safepoint()

define linkonce_odr hidden ptr addrspace(1) @helix_late_decode(i32 %e) #1 {
entry:
  %z = zext i32 %e to i64
  %s = shl i64 %z, 3
  %b = load i64, ptr getelementptr (%state, ptr @scalanative_GC_helix_state, i32 0, i32 6), align 8, !invariant.load !0
  %a = add i64 %b, %s
  %nz = icmp ne i32 %e, 0
  %m = sext i1 %nz to i64
  %r = and i64 %a, %m
  %raw = inttoptr i64 %r to ptr
  %p = addrspacecast ptr %raw to ptr addrspace(1)
  ret ptr addrspace(1) %p
}

define linkonce_odr hidden i32 @helix_late_encode(ptr addrspace(1) %p) #2 {
entry:
  %raw = addrspacecast ptr addrspace(1) %p to ptr
  %a = ptrtoint ptr %raw to i64
  %b = load i64, ptr getelementptr (%state, ptr @scalanative_GC_helix_state, i32 0, i32 6), align 8, !invariant.load !0
  %d = sub i64 %a, %b
  %s = lshr i64 %d, 3
  %t = trunc i64 %s to i32
  %nz = icmp ne i64 %a, 0
  %m = sext i1 %nz to i32
  %r = and i32 %t, %m
  ret i32 %r
}

define ptr @scalanative_GC_helix_load_barrier(ptr %ref, ptr %slot) #0 {
entry:
  %null = icmp eq ptr %ref, null
  br i1 %null, label %done, label %move
move:
  %to = getelementptr %node, ptr %ref, i64 4
  %a = ptrtoint ptr %to to i64
  %b = ptrtoint ptr @heap to i64
  %d = sub i64 %a, %b
  %s = lshr i64 %d, 3
  %c = trunc i64 %s to i32
  store i32 %c, ptr %slot, align 4
  br label %done
done:
  %r = phi ptr [ null, %entry ], [ %to, %move ]
  ret ptr %r
}

attributes #0 = { noinline nounwind "gc-leaf-function" }
attributes #1 = { noinline nounwind willreturn "helix-late-decode" }
attributes #2 = { noinline nounwind willreturn "helix-late-encode" }
!0 = !{}
EOF_PRELUDE

mk() { cat "$WORK_DIR/prelude.ll" - > "$WORK_DIR/$1.ll"; }

# The heap for the cases that run: nodes 1, 2, 3 and their copies 5, 6, 7 in a
# list, with the values 1, 2, 4 and 10, 20, 40.
cat > "$WORK_DIR/main.ll" << 'EOF_T'
define void @node(i32 %i, i32 %next, i32 %value) {
  %n = getelementptr [16 x %node], ptr @heap, i32 0, i32 %i
  store i32 %next, ptr %n, align 4
  %v = getelementptr %node, ptr %n, i32 0, i32 1
  store i32 %value, ptr %v, align 4
  ret void
}
define i32 @main(i32 %argc, ptr %argv) {
  %b = ptrtoint ptr @heap to i64
  store i64 %b, ptr getelementptr (%state, ptr @scalanative_GC_helix_state, i32 0, i32 6), align 8
  %evac = icmp sgt i32 %argc, 1
  %flag = zext i1 %evac to i8
  store i8 %flag, ptr @scalanative_GC_helix_state, align 8
  call void @node(i32 1, i32 2, i32 1)
  call void @node(i32 2, i32 3, i32 2)
  call void @node(i32 3, i32 0, i32 4)
  call void @node(i32 5, i32 2, i32 10)
  call void @node(i32 6, i32 3, i32 20)
  call void @node(i32 7, i32 0, i32 40)
  %n = getelementptr [16 x %node], ptr @heap, i32 0, i32 1
  %p = addrspacecast ptr %n to ptr addrspace(1)
  %r = call i32 @t(ptr addrspace(1) %p)
  ret i32 %r
}
EOF_T

# 1. The sum over a list: the decode and the slow path of the barrier meet
# before the null test. 1 + 2 + 4 or, with the barrier active, 1 + 20 + 40.
{ cat "$WORK_DIR/main.ll"; cat << 'EOF_T'
define i32 @t(ptr addrspace(1) %first) gc "statepoint-example" {
entry:
  br label %loop
loop:
  %p = phi ptr addrspace(1) [ %first, %entry ], [ %next, %join ]
  %sum = phi i32 [ 0, %entry ], [ %sum1, %join ]
  %null = icmp eq ptr addrspace(1) %p, null
  br i1 %null, label %done, label %body
body:
  %vp = getelementptr %node, ptr addrspace(1) %p, i64 0, i32 1
  %v = load i32, ptr addrspace(1) %vp, align 4
  %sum1 = add i32 %sum, %v
  %slot = addrspacecast ptr addrspace(1) %p to ptr
  %c = load i32, ptr %slot, align 4
  %d = call ptr addrspace(1) @helix_late_decode(i32 %c)
  %flag = load i8, ptr @scalanative_GC_helix_state, align 8
  %active = icmp ne i8 %flag, 0
  br i1 %active, label %slow, label %join
slow:
  %raw = addrspacecast ptr addrspace(1) %d to ptr
  %new = call ptr @scalanative_GC_helix_load_barrier(ptr %raw, ptr %slot)
  %newm = addrspacecast ptr %new to ptr addrspace(1)
  br label %join
join:
  %next = phi ptr addrspace(1) [ %d, %body ], [ %newm, %slow ]
  br label %loop
done:
  ret i32 %sum
}
EOF_T
} | mk list

# 2. A reference moves from one slot to another. The value that was read is
# stored on the fast path. Reads node 1's slot, writes node 3's, and returns
# both nodes' slots as one number.
{ cat "$WORK_DIR/main.ll"; cat << 'EOF_T'
define i32 @t(ptr addrspace(1) %first) gc "statepoint-example" {
entry:
  %from = addrspacecast ptr addrspace(1) %first to ptr
  %c = load i32, ptr %from, align 4
  %d = call ptr addrspace(1) @helix_late_decode(i32 %c)
  %flag = load i8, ptr @scalanative_GC_helix_state, align 8
  %active = icmp ne i8 %flag, 0
  br i1 %active, label %slow, label %join
slow:
  %raw = addrspacecast ptr addrspace(1) %d to ptr
  %new = call ptr @scalanative_GC_helix_load_barrier(ptr %raw, ptr %from)
  %newm = addrspacecast ptr %new to ptr addrspace(1)
  br label %join
join:
  %ref = phi ptr addrspace(1) [ %d, %entry ], [ %newm, %slow ]
  %e = call i32 @helix_late_encode(ptr addrspace(1) %ref)
  %to = getelementptr %node, ptr addrspace(1) %first, i64 2
  %toraw = addrspacecast ptr addrspace(1) %to to ptr
  store volatile i32 %e, ptr %toraw, align 4
  %a = load volatile i32, ptr %from, align 4
  %b = load volatile i32, ptr %toraw, align 4
  %a16 = mul i32 %a, 16
  %r = add i32 %a16, %b
  ret i32 %r
}
EOF_T
} | mk move

# 3. The same with null in the slot: 0 on both paths.
sed 's/@node(i32 1, i32 2, i32 1)/@node(i32 1, i32 0, i32 1)/' \
  "$WORK_DIR/move.ll" > "$WORK_DIR/move_null.ll"

# 4. A safepoint between the joined reference and its null test. The safepoint
# must be told about the reference, not about the sum, which is the heap base
# when the reference is null.
mk safepoint_before_test << 'EOF_T'
define i32 @t(ptr addrspace(1) %first) gc "statepoint-example" {
entry:
  %slot = addrspacecast ptr addrspace(1) %first to ptr
  %c = load i32, ptr %slot, align 4
  %d = call ptr addrspace(1) @helix_late_decode(i32 %c)
  %flag = load i8, ptr @scalanative_GC_helix_state, align 8
  %active = icmp ne i8 %flag, 0
  br i1 %active, label %slow, label %join
slow:
  %raw = addrspacecast ptr addrspace(1) %d to ptr
  %new = call ptr @scalanative_GC_helix_load_barrier(ptr %raw, ptr %slot)
  %newm = addrspacecast ptr %new to ptr addrspace(1)
  br label %join
join:
  %p = phi ptr addrspace(1) [ %d, %entry ], [ %newm, %slow ]
  call void @safepoint()
  %null = icmp eq ptr addrspace(1) %p, null
  br i1 %null, label %done, label %some
some:
  %vp = getelementptr %node, ptr addrspace(1) %p, i64 0, i32 1
  %v = load i32, ptr addrspace(1) %vp, align 4
  ret i32 %v
done:
  ret i32 0
}
EOF_T

# 5. A safepoint behind the null test reads the sum, which is the reference
# there, and the field is read through its relocation.
mk safepoint_after_test << 'EOF_T'
define i32 @t(ptr addrspace(1) %first) gc "statepoint-example" {
entry:
  %slot = addrspacecast ptr addrspace(1) %first to ptr
  %c = load i32, ptr %slot, align 4
  %d = call ptr addrspace(1) @helix_late_decode(i32 %c)
  %null = icmp eq ptr addrspace(1) %d, null
  br i1 %null, label %done, label %some
some:
  call void @safepoint()
  %vp = getelementptr %node, ptr addrspace(1) %d, i64 0, i32 1
  %v = load i32, ptr addrspace(1) %vp, align 4
  ret i32 %v
done:
  ret i32 0
}
EOF_T

# 6. A safepoint between the read and the store of a reference: the store must
# encode the relocated reference.
mk safepoint_before_store << 'EOF_T'
define void @t(ptr addrspace(1) %first, ptr %to) gc "statepoint-example" {
entry:
  %slot = addrspacecast ptr addrspace(1) %first to ptr
  %c = load i32, ptr %slot, align 4
  %d = call ptr addrspace(1) @helix_late_decode(i32 %c)
  %flag = load i8, ptr @scalanative_GC_helix_state, align 8
  %active = icmp ne i8 %flag, 0
  br i1 %active, label %slow, label %join
slow:
  %raw = addrspacecast ptr addrspace(1) %d to ptr
  %new = call ptr @scalanative_GC_helix_load_barrier(ptr %raw, ptr %slot)
  %newm = addrspacecast ptr %new to ptr addrspace(1)
  br label %join
join:
  %p = phi ptr addrspace(1) [ %d, %entry ], [ %newm, %slow ]
  call void @safepoint()
  %e = call i32 @helix_late_encode(ptr addrspace(1) %p)
  store i32 %e, ptr %to, align 4
  ret void
}
EOF_T

# 7. The joined reference is needed where it may be null: nothing to win, so
# the PHI node stays whole.
mk escapes << 'EOF_T'
declare void @use(ptr addrspace(1)) #0
define i32 @t(ptr addrspace(1) %first) gc "statepoint-example" {
entry:
  %slot = addrspacecast ptr addrspace(1) %first to ptr
  %c = load i32, ptr %slot, align 4
  %d = call ptr addrspace(1) @helix_late_decode(i32 %c)
  %flag = load i8, ptr @scalanative_GC_helix_state, align 8
  %active = icmp ne i8 %flag, 0
  br i1 %active, label %slow, label %join
slow:
  %raw = addrspacecast ptr addrspace(1) %d to ptr
  %new = call ptr @scalanative_GC_helix_load_barrier(ptr %raw, ptr %slot)
  %newm = addrspacecast ptr %new to ptr addrspace(1)
  br label %join
join:
  %p = phi ptr addrspace(1) [ %d, %entry ], [ %newm, %slow ]
  call void @use(ptr addrspace(1) %p)
  %null = icmp eq ptr addrspace(1) %p, null
  br i1 %null, label %done, label %some
some:
  %vp = getelementptr %node, ptr addrspace(1) %p, i64 0, i32 1
  %v = load i32, ptr addrspace(1) %vp, align 4
  ret i32 %v
done:
  ret i32 0
}
EOF_T

# 8. Only the null test reads the reference: the select and the sum both die,
# the sum as an operand of the select.
mk only_tested << 'EOF_T'
define i1 @t(ptr addrspace(1) %first) gc "statepoint-example" {
entry:
  %slot = addrspacecast ptr addrspace(1) %first to ptr
  %c = load i32, ptr %slot, align 4
  %d = call ptr addrspace(1) @helix_late_decode(i32 %c)
  %null = icmp eq ptr addrspace(1) %d, null
  ret i1 %null
}
EOF_T

cat > "$WORK_DIR/check.py" << 'EOF_PY'
import re, sys
name, level, path = sys.argv[1:4]
text = open(path).read()
m = re.search(r'define [^\n]*@t\(.*?\n}\n', text, re.S)
if not m: sys.exit(f"{name}: function @t not found")
body = m.group(0)

def fail(msg):
    sys.stderr.write(body)
    sys.exit(f"{name} ({level}): {msg}")

# value -> its defining line
defs = dict(re.findall(r'^\s*(%[\w.]+) = (.*)$', body, re.M))
live = re.findall(r'"gc-live"\(([^)]*(?:\)[^)]*)*?)\)\s*\]', body)

def blocks():
    out, cur = {}, '%entry'
    for l in body.split('\n')[1:]:
        b = re.match(r'([\w.]+):', l)
        if b: cur = '%' + b.group(1)
        else: out.setdefault(cur, []).append(l)
    return out

def is_masked(v):
    """Does pointer v hold null, rather than the base, for a null reference?"""
    d = defs.get(v, '')
    if d.startswith(('addrspacecast', 'bitcast')):
        return is_masked(re.search(r'%[\w.]+', d).group(0))
    if d.startswith('inttoptr'):
        d = defs[re.search(r'%[\w.]+', d).group(0)]
        return d.startswith(('and', 'select'))
    if d.startswith('phi'):
        return all(is_masked(x) for x in re.findall(r'\[ (%[\w.]+),', d))
    return True

def hot():
    """The blocks but the slow path of the barrier."""
    return {b: ls for b, ls in blocks().items()
            if not any('@scalanative_GC_helix_load_barrier' in l for l in ls)}

if name in ('list', 'move', 'move_null'):
    for b, ls in hot().items():
        for l in ls:
            if re.search(r'= select |= and |= sext i1', l) and level == 'O2':
                fail(f"a select is left on the fast path, in {b}")
    if name == 'list':
        for l in body.split('\n'):
            t = re.search(r'= icmp (?:eq|ne) ptr addrspace\(1\) (%[\w.]+), null', l)
            if t and t.group(1) != '%first': fail("a decoded reference is tested")
    elif level == 'O2':
        for b, ls in hot().items():
            if any('ptrtoint' in l for l in ls): fail(f"an encode is left in {b}")
elif name == 'safepoint_before_test':
    if not live: fail("no live reference at the safepoint")
    for v in re.findall(r'%[\w.]+', live[0]):
        if not is_masked(v): fail(f"the safepoint may see the heap base in {v}")
elif name == 'safepoint_after_test':
    if not live: fail("no live reference at the safepoint")
    if re.search(r'icmp (eq|ne) ptr addrspace\(1\)', body):
        fail("the decoded reference is tested")
    tail = body.split('gc.relocate', 1)
    if len(tail) != 2 or 'load i32' not in tail[1]:
        fail("the field is not read behind the relocation")
elif name == 'safepoint_before_store':
    tail = body.split('gc.statepoint', 1)[1]
    enc = re.search(r'ptrtoint ptr (%[\w.]+)', tail)
    if not enc: fail("no encode behind the safepoint")
    stored = re.search(r'store i32 (%[\w.]+), ptr %to', tail).group(1)
    if stored not in tail.split('store i32')[0]: fail("the store reads a value from before")
    if 'ref.compressed' in body: fail("a compressed value crosses the safepoint")
elif name == 'escapes':
    if 'ref.sum' in body: fail("the PHI node was split for nothing")
elif name == 'only_tested':
    if 'inttoptr' in body: fail("the reference is decoded for nothing")
EOF_PY

fails=0
run_case() {
  name="$1"; level="$2"; shift 2
  out_ll="$WORK_DIR/$name.$level.out.ll"
  "$OPT" -load-pass-plugin="$PLUGIN" -passes="default<$level>" -S \
    "$WORK_DIR/$name.ll" -o "$out_ll"
  "$OPT" -passes=verify -disable-output "$out_ll"
  python3 "$WORK_DIR/check.py" "$name" "$level" "$out_ll"
  "$LLC" -O2 -filetype=obj "$out_ll" -o "$WORK_DIR/$name.$level.o"
  # The expected exit codes of a run with the barrier idle and active.
  [ $# -gt 0 ] || return 0
  # The interpreter knows no collector; the function has no safepoint anyway.
  sed 's/ gc "statepoint-example"//' "$out_ll" > "$out_ll.run.ll"
  for want in "$@"; do
    got=0
    if [ "$want" = "$1" ]; then "$LLI" "$out_ll.run.ll" || got=$?
    else "$LLI" "$out_ll.run.ll" active || got=$?; fi
    if [ "$got" != "$want" ]; then
      echo "FAIL: $name ($level) returned $got, expected $want" >&2
      fails=$((fails + 1))
    fi
  done
}

for fold in 1 0; do
  HELIX_SP_DECODE_FOLD=$fold; export HELIX_SP_DECODE_FOLD
  # Without the step the results are the same; only the shapes differ.
  [ "$fold" = 1 ] || echo 'pass' > "$WORK_DIR/check.py"
  for level in O0 O2; do
    run_case list $level 7 61
    run_case move $level 34 102
    run_case move_null $level 0 0
    for name in safepoint_before_test safepoint_after_test \
        safepoint_before_store escapes only_tested; do
      run_case $name $level
    done
  done
done
[ "$fails" -eq 0 ] || exit 1

echo "test_decode_fold: OK (LLVM $LLVM_MAJOR)"

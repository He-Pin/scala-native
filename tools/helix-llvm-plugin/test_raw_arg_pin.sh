#!/usr/bin/env sh
# SPDX-License-Identifier: Apache-2.0
#
# Copyright 2026 Scala Native Contributors
#
# A raw pointer into a managed object that is passed to a safepoint call must
# keep the object alive and in place for the duration of the call. Checks the
# pin entries of the statepoint plugin in the IR and in the emitted stack map,
# also after the optimizer plugin, to which the pins look like dead code.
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

cat > "$WORK_DIR/pin.ll" << 'EOF'
target triple = "x86_64-pc-linux-gnu"

declare void @use_raw(ptr)
declare void @use_two(ptr, ptr)
declare void @leaf(ptr) #1
declare i32 @personality(...)

; The object is dead after the call: only the pin keeps it.
define void @pin_dead_base(ptr addrspace(1) %obj) gc "statepoint-example" {
entry:
  %f = getelementptr i8, ptr addrspace(1) %obj, i64 16
  %raw = addrspacecast ptr addrspace(1) %f to ptr
  call void @use_raw(ptr %raw)
  ret void
}

; The object is used after the call: relocated as usual, and pinned as well.
define i64 @pin_live_base(ptr addrspace(1) %obj) gc "statepoint-example" {
entry:
  %raw = addrspacecast ptr addrspace(1) %obj to ptr
  %elem = getelementptr i64, ptr %raw, i64 3
  call void @use_raw(ptr %elem)
  %v = load i64, ptr addrspace(1) %obj
  ret i64 %v
}

; Two raw pointers into the same object need one pin.
define void @pin_two_args_same_base(ptr addrspace(1) %obj) gc "statepoint-example" {
entry:
  %f = getelementptr i8, ptr addrspace(1) %obj, i64 16
  %g = getelementptr i8, ptr addrspace(1) %obj, i64 24
  %rf = addrspacecast ptr addrspace(1) %f to ptr
  %rg = addrspacecast ptr addrspace(1) %g to ptr
  call void @use_two(ptr %rf, ptr %rg)
  ret void
}

; Raw pointers into two objects need a pin each.
define void @pin_two_objects(ptr addrspace(1) %a, ptr addrspace(1) %b) gc "statepoint-example" {
entry:
  %ra = addrspacecast ptr addrspace(1) %a to ptr
  %rb = addrspacecast ptr addrspace(1) %b to ptr
  call void @use_two(ptr %ra, ptr %rb)
  ret void
}

; Either object may be the one passed.
define void @pin_select(ptr addrspace(1) %a, ptr addrspace(1) %b, i1 %c) gc "statepoint-example" {
entry:
  %ra = addrspacecast ptr addrspace(1) %a to ptr
  %rb = addrspacecast ptr addrspace(1) %b to ptr
  %r = select i1 %c, ptr %ra, ptr %rb
  call void @use_raw(ptr %r)
  ret void
}

; The pin belongs to the call on both of its edges.
define void @pin_invoke(ptr addrspace(1) %obj) gc "statepoint-example" personality ptr @personality {
entry:
  %f = getelementptr i8, ptr addrspace(1) %obj, i64 16
  %raw = addrspacecast ptr addrspace(1) %f to ptr
  invoke void @use_raw(ptr %raw) to label %ok unwind label %pad
ok:
  ret void
pad:
  %lp = landingpad token cleanup
  ret void
}

; The pin is taken from the object where it is after an earlier safepoint.
define void @pin_after_safepoint(ptr addrspace(1) %obj) gc "statepoint-example" {
entry:
  call void @use_raw(ptr null)
  %raw = addrspacecast ptr addrspace(1) %obj to ptr
  call void @use_raw(ptr %raw)
  ret void
}

; Only one way into the block passes a pointer into a managed object, which
; does not exist on the other way: the pin follows the PHI node.
define void @pin_phi(ptr %slot, ptr %other, i1 %c) gc "statepoint-example" {
entry:
  br i1 %c, label %managed, label %unmanaged
managed:
  %obj = load ptr addrspace(1), ptr %slot
  %f = getelementptr i8, ptr addrspace(1) %obj, i64 16
  %rf = addrspacecast ptr addrspace(1) %f to ptr
  br label %join
unmanaged:
  br label %join
join:
  %raw = phi ptr [ %rf, %managed ], [ %other, %unmanaged ]
  call void @use_raw(ptr %raw)
  ret void
}

; A raw pointer that walks over an object in a loop, passed on every round.
define void @pin_loop(ptr addrspace(1) %obj, i64 %n) gc "statepoint-example" {
entry:
  %start = addrspacecast ptr addrspace(1) %obj to ptr
  br label %loop
loop:
  %p = phi ptr [ %start, %entry ], [ %next, %loop ]
  %i = phi i64 [ 0, %entry ], [ %i.next, %loop ]
  call void @use_raw(ptr %p)
  %next = getelementptr i64, ptr %p, i64 1
  %i.next = add i64 %i, 1
  %done = icmp eq i64 %i.next, %n
  br i1 %done, label %exit, label %loop
exit:
  ret void
}

; Neither way into the block passes a pointer of known origin, so either may
; point into a managed object: the raw pointer pins itself.
define void @self_pin_phi(ptr %a, ptr %b, i1 %c) gc "statepoint-example" {
entry:
  br i1 %c, label %left, label %right
left:
  call void @leaf(ptr %a)
  br label %join
right:
  call void @leaf(ptr %b)
  br label %join
join:
  %raw = phi ptr [ %a, %left ], [ %b, %right ]
  call void @use_raw(ptr %raw)
  ret void
}

; A raw pointer of unknown origin pins itself. The runtime ignores the pin
; when the address is outside of the heap.
define i64 @self_pin_arg(ptr %raw, ptr addrspace(1) %obj) gc "statepoint-example" {
entry:
  call void @use_raw(ptr %raw)
  %v = load i64, ptr addrspace(1) %obj
  ret i64 %v
}

; It does so as well when it is only read after the safepoint.
define i64 @self_pin_live(ptr %raw) gc "statepoint-example" {
entry:
  call void @use_raw(ptr null)
  %v = load i64, ptr %raw
  ret i64 %v
}

; No pin for a raw pointer that is dead at the safepoint, nor for memory that
; is known to be outside of the heap.
define i64 @no_pin_dead_raw(ptr %raw) gc "statepoint-example" {
entry:
  %v = load i64, ptr %raw
  call void @use_raw(ptr null)
  ret i64 %v
}

define void @no_pin_stack() gc "statepoint-example" {
entry:
  %slot = alloca [4 x i64]
  call void @use_raw(ptr %slot)
  ret void
}

; A call that cannot reach a safepoint needs no pin.
define void @no_pin_leaf(ptr addrspace(1) %obj) gc "statepoint-example" {
entry:
  %raw = addrspacecast ptr addrspace(1) %obj to ptr
  call void @leaf(ptr %raw)
  call void @use_raw(ptr null)
  ret void
}

attributes #1 = { "gc-leaf-function" }
EOF

cat > "$WORK_DIR/check.py" << 'EOF'
import re
import sys

ir_path, map_path = sys.argv[1], sys.argv[2]

# --- IR ---------------------------------------------------------------------
funcs = {}
order = []
name, body = None, []
for line in open(ir_path):
    m = re.match(r'define .*@([A-Za-z0-9_.]+)\(', line)
    if m:
        name, body = m.group(1), []
        order.append(name)
    elif name is not None:
        if line.startswith('}'):
            funcs[name] = body
            name = None
        else:
            body.append(line.rstrip('\n'))


def fail(msg):
    print('FAIL: ' + msg)
    sys.exit(1)


def statepoints(fn):
    return [l for l in funcs[fn] if 'gc.statepoint' in l]


def gc_live(line):
    m = re.search(r'"gc-live"\((.*)\) \]', line)
    return re.findall(r'%[A-Za-z0-9_.]+', m.group(1)) if m else []


def pins(fn):
    """Pin name -> the pointer it is one byte past."""
    out = {}
    for l in funcs[fn]:
        m = re.match(r'\s*(%helix\.pin[0-9]*) = getelementptr i8, '
                     r'ptr addrspace\(1\) (%[A-Za-z0-9_.]+), i64 1$', l)
        if m:
            out[m.group(1)] = m.group(2)
    return out


def relocs(fn):
    """(result, base, derived) of every gc.relocate, named from its comment."""
    out = []
    for l in funcs[fn]:
        m = re.match(r'\s*(%[A-Za-z0-9_.]+) = .*gc\.relocate.*; '
                     r'\((%[A-Za-z0-9_.]+), (%[A-Za-z0-9_.]+)\)', l)
        if m:
            out.append(m.groups())
    return out


def pin_relocs(fn):
    return [r for r in relocs(fn) if re.fullmatch(r'%helix\.pin\d*', r[1])]


def expect_pins(fn, bases, live_others=()):
    """One statepoint with the raw argument, a self-based pin per object."""
    ps = pins(fn)
    if sorted(ps.values()) != sorted(bases):
        fail('%s: pins %r, expected one past each of %r' % (fn, ps, bases))
    sp = [l for l in statepoints(fn) if any(p in gc_live(l) for p in ps)]
    if len(sp) != 1:
        fail('%s: %d statepoints carry a pin' % (fn, len(sp)))
    live = gc_live(sp[0])
    if sorted(live) != sorted(list(ps) + list(live_others)):
        fail('%s: gc-live is %r' % (fn, live))
    prs = pin_relocs(fn)
    if sorted(r[1] for r in prs) != sorted(ps):
        fail('%s: pin relocations %r' % (fn, prs))
    for res, base, derived in prs:
        if base != derived:
            fail('%s: pin %s is based on %s' % (fn, derived, base))
        uses = [l for l in funcs[fn]
                if re.search(re.escape(res) + r'\b', l.split('=', 1)[-1])
                and not l.lstrip().startswith(res + ' =')]
        if uses:
            fail('%s: the relocated pin is read: %r' % (fn, uses))


def expect_self_pin(fn, raw, live_others=()):
    """One statepoint that carries `raw | 1` as a root based on itself."""
    ints = [m.group(1) for m in (re.match(
        r'\s*(%\S+) = ptrtoint ptr ' + re.escape(raw) + ' to i64$', l)
        for l in funcs[fn]) if m]
    tags = [m.group(1) for m in (re.match(
        r'\s*(%\S+) = or i64 (%\S+), 1$', l) for l in funcs[fn])
        if m and m.group(2) in ints]
    ps = [m.group(1) for m in (re.match(
        r'\s*(%helix\.rawpin\d*) = inttoptr i64 (%\S+) to '
        r'ptr addrspace\(1\)$', l) for l in funcs[fn])
        if m and m.group(2) in tags]
    if len(ps) != 1:
        fail('%s: self pins of %s: %r' % (fn, raw, ps))
    sp = [l for l in statepoints(fn) if ps[0] in gc_live(l)]
    if len(sp) != 1:
        fail('%s: %d statepoints carry the self pin' % (fn, len(sp)))
    if sorted(gc_live(sp[0])) != sorted(ps + list(live_others)):
        fail('%s: gc-live is %r' % (fn, gc_live(sp[0])))
    if any(b != d for _, b, d in relocs(fn) if b in ps or d in ps):
        fail('%s: the self pin has another base' % fn)


def expect_no_pins(fn):
    if any('helix.pin' in l or 'helix.rawpin' in l for l in funcs[fn]):
        fail('%s: unexpected pin' % fn)


expect_pins('pin_dead_base', ['%obj'])
expect_pins('pin_live_base', ['%obj'], live_others=['%obj'])
expect_pins('pin_two_args_same_base', ['%obj'])
expect_pins('pin_two_objects', ['%a', '%b'])

# The select of raw pointers may have been turned into a select of managed
# ones ahead of the plugin: one pin on the selected object, or one on each.
sel = pins('pin_select')
if sorted(sel.values()) != ['%a', '%b']:
    if len(sel) != 1:
        fail('pin_select: pins %r' % sel)
    src = list(sel.values())[0]
    if not any(re.match(r'\s*' + re.escape(src) + r' = select i1 %c, '
                        r'ptr addrspace\(1\) %a, ptr addrspace\(1\) %b', l)
               for l in funcs['pin_select']):
        fail('pin_select: pin on %s, which does not select %%a or %%b' % src)
expect_pins('pin_select', list(sel.values()))

expect_pins('pin_invoke', ['%obj'])
pad = False
for l in funcs['pin_invoke']:
    if re.match(r'\s*%\S+ = landingpad', l):
        pad = True
    elif pad and 'gc.relocate' in l:
        fail('pin_invoke: relocation of the pin on the unwind edge')
    elif re.match(r'^[A-Za-z0-9_.]+:', l):
        pad = False

# After the first safepoint the object is known by its relocated name.
after = pins('pin_after_safepoint')
first = relocs('pin_after_safepoint')[0]
if first[1] != '%obj' or list(after.values()) != [first[0]]:
    fail('pin_after_safepoint: pins %r, first relocation %r' % (after, first))
expect_pins('pin_after_safepoint', [first[0]])

# The pinned object is the loaded one on one edge and no object on the other.
# There the pointer itself is a root, as it may still be one into an object.
phi = pins('pin_phi')
if list(phi.values()) != ['%helix.pin.obj']:
    fail('pin_phi: pins %r' % phi)
mirror = [l for l in funcs['pin_phi'] if '%helix.pin.obj = ' in l]
if len(mirror) != 1 or not re.match(
        r'\s*%helix\.pin\.obj = phi ptr addrspace\(1\) '
        r'\[ (%obj|null), %\w+ \], \[ (%obj|null), %\w+ \]$', mirror[0]) \
        or '%obj' not in mirror[0] or 'null' not in mirror[0]:
    fail('pin_phi: the pinned object is %r' % mirror)
expect_self_pin('pin_phi', '%raw', live_others=list(phi))

# In the loop the object is pinned at every call. It may be live as an
# ordinary root as well, which the pin keeps in place.
loop = pins('pin_loop')
if len(loop) != 1:
    fail('pin_loop: pins %r' % loop)
loop_sp = statepoints('pin_loop')
if len(loop_sp) != 1 or list(loop)[0] not in gc_live(loop_sp[0]):
    fail('pin_loop: the call in the loop carries no pin')
if len(pin_relocs('pin_loop')) != 1:
    fail('pin_loop: pin relocations %r' % pin_relocs('pin_loop'))

# The PHI node may have become a select ahead of the plugin.
phi_sp = [l for l in statepoints('self_pin_phi') if '@use_raw' in l]
phi_arg = re.search(r'@use_raw, i32 1, i32 0, ptr (%[A-Za-z0-9_.]+),', phi_sp[0])
if len(phi_sp) != 1 or not phi_arg:
    fail('self_pin_phi: no call with the merged pointer')
expect_self_pin('self_pin_phi', phi_arg.group(1))
expect_self_pin('self_pin_arg', '%raw', live_others=['%obj'])
expect_self_pin('self_pin_live', '%raw')
expect_no_pins('no_pin_dead_raw')
expect_no_pins('no_pin_stack')
expect_no_pins('no_pin_leaf')

# --- Stack map --------------------------------------------------------------
# Records come in the order of the statepoints, functions in file order.
records = []
for line in open(map_path):
    line = line.strip()
    if line.startswith('Record ID'):
        records.append([])
    else:
        m = re.match(r'#\d+: (.*), size: \d+', line)
        if m and records:
            records[-1].append(m.group(1))

per_fn = {}
it = iter(records)
for fn in order:
    per_fn[fn] = [next(it) for _ in statepoints(fn)]
if next(it, None) is not None:
    fail('more stack map records than statepoints')


def roots(rec):
    """Base/derived location pairs after the three header constants, the last of
    which counts the deopt operands that follow it: the plugin lists there the
    stack slots that may hold a reference."""
    deopt = re.match(r'Constant (\d+)$', rec[2])
    if not deopt:
        fail('no number of deopt operands: %r' % rec)
    locs = rec[3 + int(deopt.group(1)):]
    if len(locs) % 2:
        fail('odd number of root locations: %r' % rec)
    return [(locs[i], locs[i + 1]) for i in range(0, len(locs), 2)]


def expect_self_roots(fn, idx, count):
    rs = roots(per_fn[fn][idx])
    if len(rs) != count:
        fail('%s: stack map has %d roots, expected %d: %r'
             % (fn, len(rs), count, rs))
    for base, derived in rs:
        if base != derived or not base.startswith('Indirect'):
            fail('%s: root %r is not one stack slot' % (fn, (base, derived)))
    if len(set(rs)) != count:
        fail('%s: roots share a stack slot: %r' % (fn, rs))


expect_self_roots('pin_dead_base', 0, 1)
expect_self_roots('pin_live_base', 0, 2)
expect_self_roots('pin_two_args_same_base', 0, 1)
expect_self_roots('pin_two_objects', 0, 2)
expect_self_roots('pin_select', 0, len(sel))
expect_self_roots('pin_invoke', 0, 1)
expect_self_roots('pin_after_safepoint', 0, 1)
expect_self_roots('pin_after_safepoint', 1, 1)
expect_self_roots('pin_phi', 0, 2)
if not 1 <= len(roots(per_fn['pin_loop'][0])) <= 2:
    fail('pin_loop: stack map roots %r' % per_fn['pin_loop'][0])
expect_self_roots('self_pin_phi', 0, 1)
expect_self_roots('self_pin_arg', 0, 2)
expect_self_roots('self_pin_live', 0, 1)
expect_self_roots('no_pin_dead_raw', 0, 0)
expect_self_roots('no_pin_stack', 0, 0)
expect_self_roots('no_pin_leaf', 0, 0)
print('OK')
EOF

# check <name> <opt options>
check() {
  out="$WORK_DIR/$1"
  shift
  "$OPT" "$@" -passes='default<O2>' -S "$WORK_DIR/pin.ll" -o "$out.ll"
  "$OPT" -passes=verify -disable-output "$out.ll"
  "$LLC" -O2 -filetype=obj "$out.ll" -o "$out.o"
  "$READOBJ" --stackmap "$out.o" > "$out.stackmap"
  python3 "$WORK_DIR/check.py" "$out.ll" "$out.stackmap"
}

check statepoints -load-pass-plugin="$PLUGIN"
check optimized -load-pass-plugin="$PLUGIN" -load-pass-plugin="$OPTIMIZER"
echo "PASS: raw argument pins (LLVM $LLVM_MAJOR)"

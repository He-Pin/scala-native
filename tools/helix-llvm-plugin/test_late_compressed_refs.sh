#!/usr/bin/env sh
# SPDX-License-Identifier: Apache-2.0
#
# Copyright 2026 Scala Native Contributors
#
# Late compressed-reference lowering (GC_HELIX_LATE_COMPRESSED_REFS):
# no i32 compressed reference may be live across a statepoint, whatever the
# optimizer did with the opaque decode/encode helper calls.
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

# Shared prelude: Helix state global and the helper definitions, shaped like the
# ones the Scala backend emits (heap-only variants).
cat > "$WORK_DIR/prelude.ll" << 'EOF_PRELUDE'
target triple = "x86_64-pc-linux-gnu"

%state = type { i8, i8, i8, i8, i64, i64, i64, i64, ptr, ptr, ptr }
@scalanative_GC_helix_state = external global %state

declare void @safepoint()
declare void @may_throw()
declare i32 @__gxx_personality_v0(...)
declare i32 @__CxxFrameHandler3(...)
declare void @sink(i32)

define linkonce_odr hidden ptr addrspace(1) @helix_late_decode(i32 %e) #1 {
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

define linkonce_odr hidden i32 @helix_late_encode(ptr addrspace(1) %p) #2 {
entry:
  %raw = addrspacecast ptr addrspace(1) %p to ptr
  %a = ptrtoint ptr %raw to i64
  %bp = getelementptr %state, ptr @scalanative_GC_helix_state, i32 0, i32 6
  %b = load i64, ptr %bp, align 8, !invariant.load !0
  %d = sub i64 %a, %b
  %s = lshr i64 %d, 3
  %t = trunc i64 %s to i32
  %nz = icmp ne i64 %a, 0
  %m = sext i1 %nz to i32
  %r = and i32 %t, %m
  ret i32 %r
}

attributes #1 = { noinline nounwind willreturn "helix-late-decode" }
attributes #2 = { noinline nounwind willreturn "helix-late-encode" }
!0 = !{}
EOF_PRELUDE

mk() {
  # mk <name>: prelude followed by the body on stdin.
  cat "$WORK_DIR/prelude.ll" - > "$WORK_DIR/$1.ll"
}

# 1. Decode sunk below a safepoint: only the i32 would cross.
mk decode_sunk << 'EOF_T'
define ptr addrspace(1) @t(ptr addrspace(1) %o) gc "statepoint-example" {
entry:
  %slot = addrspacecast ptr addrspace(1) %o to ptr
  %e = load i32, ptr %slot, align 4
  call void @safepoint()
  %p = call ptr addrspace(1) @helix_late_decode(i32 %e)
  ret ptr addrspace(1) %p
}
EOF_T

# 2. Encode hoisted above a safepoint: a stale index would be stored.
mk encode_hoisted << 'EOF_T'
define void @t(ptr addrspace(1) %o, ptr addrspace(1) %v) gc "statepoint-example" {
entry:
  %e = call i32 @helix_late_encode(ptr addrspace(1) %v)
  call void @safepoint()
  %slot = addrspacecast ptr addrspace(1) %o to ptr
  store i32 %e, ptr %slot, align 4
  ret void
}
EOF_T

# 3. Store-to-load forwarding across a safepoint: decode(encode(p)).
mk round_trip << 'EOF_T'
define ptr addrspace(1) @t(ptr addrspace(1) %v) gc "statepoint-example" {
entry:
  %e = call i32 @helix_late_encode(ptr addrspace(1) %v)
  call void @safepoint()
  %p = call ptr addrspace(1) @helix_late_decode(i32 %e)
  ret ptr addrspace(1) %p
}
EOF_T

# 3b. A field is copied across a safepoint. Without a heap base in between, the
# encode and the decode cancel out, which must not bring back the old index.
sed -n '1,/^declare void @sink/p' "$WORK_DIR/prelude.ll" > "$WORK_DIR/copied.ll"
cat >> "$WORK_DIR/copied.ll" << 'EOF_T'
define linkonce_odr hidden ptr addrspace(1) @helix_late_decode(i32 %e) #1 {
  %z = zext i32 %e to i64
  %s = shl i64 %z, 3
  %raw = inttoptr i64 %s to ptr
  %p = addrspacecast ptr %raw to ptr addrspace(1)
  ret ptr addrspace(1) %p
}

define linkonce_odr hidden i32 @helix_late_encode(ptr addrspace(1) %p) #2 {
  %raw = addrspacecast ptr addrspace(1) %p to ptr
  %a = ptrtoint ptr %raw to i64
  %s = lshr i64 %a, 3
  %t = trunc i64 %s to i32
  ret i32 %t
}

define void @t(ptr addrspace(1) %o) gc "statepoint-example" {
entry:
  %slot = addrspacecast ptr addrspace(1) %o to ptr
  %e = load i32, ptr %slot, align 4
  %p = call ptr addrspace(1) @helix_late_decode(i32 %e)
  call void @safepoint()
  %n = call i32 @helix_late_encode(ptr addrspace(1) %p)
  %to = addrspacecast ptr addrspace(1) %o to ptr
  store i32 %n, ptr %to, align 4
  ret void
}

attributes #1 = { noinline nounwind willreturn "helix-late-decode" }
attributes #2 = { noinline nounwind willreturn "helix-late-encode" }
EOF_T

# 4. Decode of a PHI whose inputs were loaded before a safepoint.
mk decode_phi << 'EOF_T'
define ptr addrspace(1) @t(ptr addrspace(1) %o, i1 %c) gc "statepoint-example" {
entry:
  %slot = addrspacecast ptr addrspace(1) %o to ptr
  br i1 %c, label %a, label %b
a:
  %e1 = load i32, ptr %slot, align 4
  call void @safepoint()
  br label %m
b:
  %slot2 = getelementptr i32, ptr %slot, i64 1
  %e2 = load i32, ptr %slot2, align 4
  br label %m
m:
  %e = phi i32 [ %e1, %a ], [ %e2, %b ]
  %p = call ptr addrspace(1) @helix_late_decode(i32 %e)
  ret ptr addrspace(1) %p
}
EOF_T

# 4b. The same where invokes make the inputs, straight on their edges to the
# PHI node: the decodes go on those edges, which have to be split for them.
mk decode_phi_invoke << 'EOF_T'
declare i32 @field(ptr addrspace(1))
declare i32 @other(ptr addrspace(1))
define ptr addrspace(1) @t(ptr addrspace(1) %o, i32 %k) gc "statepoint-example" personality ptr @__gxx_personality_v0 {
entry:
  switch i32 %k, label %m [ i32 1, label %a
                            i32 2, label %b ]
a:
  %ea = invoke i32 @field(ptr addrspace(1) %o) to label %m unwind label %lp
b:
  %eb = invoke i32 @other(ptr addrspace(1) %o) to label %m unwind label %lp
lp:
  %l = landingpad { ptr, i32 } cleanup
  ret ptr addrspace(1) null
m:
  %e = phi i32 [ %ea, %a ], [ 0, %entry ], [ %eb, %b ]
  call void @safepoint()
  %p = call ptr addrspace(1) @helix_late_decode(i32 %e)
  ret ptr addrspace(1) %p
}
EOF_T

# 5. Encode used by a PHI across an invoke safepoint.
mk encode_phi_invoke << 'EOF_T'
define i32 @t(ptr addrspace(1) %v, i1 %c) gc "statepoint-example" personality ptr @__gxx_personality_v0 {
entry:
  %e = call i32 @helix_late_encode(ptr addrspace(1) %v)
  br i1 %c, label %a, label %m
a:
  invoke void @may_throw() to label %m unwind label %lp
lp:
  %l = landingpad { ptr, i32 } cleanup
  ret i32 0
m:
  %r = phi i32 [ %e, %a ], [ 7, %entry ]
  ret i32 %r
}
EOF_T

# 5b. The same where the invoke is the only way into the PHI node's block, and
# with one more safepoint between the PHI node and its use.
mk encode_phi_invoke_single << 'EOF_T'
define i32 @t(ptr addrspace(1) %v) gc "statepoint-example" personality ptr @__gxx_personality_v0 {
entry:
  %e = call i32 @helix_late_encode(ptr addrspace(1) %v)
  invoke void @may_throw() to label %m unwind label %lp
lp:
  %l = landingpad { ptr, i32 } cleanup
  ret i32 0
m:
  %r = phi i32 [ %e, %entry ]
  call void @safepoint()
  ret i32 %r
}
EOF_T

# 6. Loop: decode hoisted out of a loop with a safepoint inside, encode kept.
mk loop << 'EOF_T'
define void @t(ptr addrspace(1) %o, i64 %n) gc "statepoint-example" {
entry:
  %slot = addrspacecast ptr addrspace(1) %o to ptr
  %e = load i32, ptr %slot, align 4
  br label %h
h:
  %i = phi i64 [ 0, %entry ], [ %i1, %h ]
  call void @safepoint()
  %p = call ptr addrspace(1) @helix_late_decode(i32 %e)
  %ps = addrspacecast ptr addrspace(1) %p to ptr
  %x = load i64, ptr %ps, align 8
  %i1 = add i64 %i, %x
  %d = icmp uge i64 %i1, %n
  br i1 %d, label %x1, label %h
x1:
  ret void
}
EOF_T

# 7. Function without a GC strategy: helpers are still inlined.
mk no_gc << 'EOF_T'
define ptr addrspace(1) @t(i32 %e) {
entry:
  %p = call ptr addrspace(1) @helix_late_decode(i32 %e)
  ret ptr addrspace(1) %p
}
EOF_T

# 8. Must be rejected: merged encodes stay live across a safepoint.
mk reject_merged << 'EOF_T'
define void @t(ptr addrspace(1) %o, ptr addrspace(1) %v, ptr addrspace(1) %w, i1 %c) gc "statepoint-example" {
entry:
  br i1 %c, label %a, label %b
a:
  %e1 = call i32 @helix_late_encode(ptr addrspace(1) %v)
  br label %m
b:
  %e2 = call i32 @helix_late_encode(ptr addrspace(1) %w)
  br label %m
m:
  %e = phi i32 [ %e1, %a ], [ %e2, %b ]
  call void @safepoint()
  %slot = addrspacecast ptr addrspace(1) %o to ptr
  store i32 %e, ptr %slot, align 4
  ret void
}
EOF_T

# 9. A reference PHI in a landing pad reads the relocated pointer, not the
# one from before the invoke. The pad is `landingpad token`, as the backend
# emits it under statepoints.
mk ptr_phi_landingpad << 'EOF_T'
define ptr addrspace(1) @t(ptr addrspace(1) %v) gc "statepoint-example" personality ptr @__gxx_personality_v0 {
entry:
  invoke void @may_throw() to label %ok unwind label %lp
ok:
  ret ptr addrspace(1) null
lp:
  %p = phi ptr addrspace(1) [ %v, %entry ]
  %l = landingpad token cleanup
  ret ptr addrspace(1) %p
}
EOF_T

# 10. Encode used by a PHI of a landing pad block across the invoke safepoint.
# The unwind edge cannot be split, so the encode has to move below the pad,
# which relies on case 9.
mk encode_phi_landingpad << 'EOF_T'
define i32 @t(ptr addrspace(1) %v) gc "statepoint-example" personality ptr @__gxx_personality_v0 {
entry:
  %e = call i32 @helix_late_encode(ptr addrspace(1) %v)
  invoke void @may_throw() to label %ok unwind label %lp
ok:
  ret i32 7
lp:
  %r = phi i32 [ %e, %entry ]
  %l = landingpad token cleanup
  ret i32 %r
}
EOF_T

# 10b. The same with one more safepoint below the pad: the encode moved into
# the pad is repaired again, and reads the pointer relocated last.
mk encode_phi_landingpad_again << 'EOF_T'
define i32 @t(ptr addrspace(1) %v) gc "statepoint-example" personality ptr @__gxx_personality_v0 {
entry:
  %e = call i32 @helix_late_encode(ptr addrspace(1) %v)
  invoke void @may_throw() to label %ok unwind label %lp
ok:
  ret i32 7
lp:
  %r = phi i32 [ %e, %entry ]
  %l = landingpad token cleanup
  call void @safepoint()
  ret i32 %r
}
EOF_T

# 11. The same with a landing pad shared by two invokes, one edge carrying a
# value that is not a reference.
mk encode_phi_landingpad_shared << 'EOF_T'
define i32 @t(ptr addrspace(1) %v, i1 %c) gc "statepoint-example" personality ptr @__gxx_personality_v0 {
entry:
  %e = call i32 @helix_late_encode(ptr addrspace(1) %v)
  br i1 %c, label %a, label %b
a:
  invoke void @may_throw() to label %ok unwind label %lp
b:
  invoke void @may_throw() to label %ok unwind label %lp
ok:
  ret i32 7
lp:
  %r = phi i32 [ %e, %a ], [ 9, %b ]
  %l = landingpad token cleanup
  ret i32 %r
}
EOF_T

# 12. The same with two encodes, of different references, reaching the shared
# landing pad over different unwind edges.
mk encode_phi_landingpad_two << 'EOF_T'
define i32 @t(ptr addrspace(1) %v, ptr addrspace(1) %w, i1 %c) gc "statepoint-example" personality ptr @__gxx_personality_v0 {
entry:
  %e = call i32 @helix_late_encode(ptr addrspace(1) %v)
  %f = call i32 @helix_late_encode(ptr addrspace(1) %w)
  br i1 %c, label %a, label %b
a:
  invoke void @may_throw() to label %ok unwind label %lp
b:
  invoke void @may_throw() to label %ok unwind label %lp
ok:
  ret i32 7
lp:
  %r = phi i32 [ %e, %a ], [ %f, %b ]
  %l = landingpad token cleanup
  ret i32 %r
}
EOF_T

# 13. A switch with two cases to one block: the PHI node has one entry per
# edge, and both must read the same re-computed encode.
mk encode_phi_switch << 'EOF_T'
define i32 @t(ptr addrspace(1) %v, i32 %k) gc "statepoint-example" {
entry:
  %e = call i32 @helix_late_encode(ptr addrspace(1) %v)
  call void @safepoint()
  switch i32 %k, label %d [
    i32 1, label %m
    i32 2, label %m
  ]
d:
  br label %m
m:
  %r = phi i32 [ %e, %entry ], [ %e, %entry ], [ 7, %d ]
  ret i32 %r
}
EOF_T

# 14. Must be rejected: the PHI node sits in a funclet pad, where the encode
# cannot be moved by this pass.
mk reject_funclet_pad << 'EOF_T'
define void @t(ptr addrspace(1) %v) gc "statepoint-example" personality ptr @__CxxFrameHandler3 {
entry:
  %e = call i32 @helix_late_encode(ptr addrspace(1) %v)
  invoke void @may_throw() to label %ok unwind label %pad
ok:
  ret void
pad:
  %r = phi i32 [ %e, %entry ]
  %cp = cleanuppad within none []
  call void @sink(i32 %r) [ "funclet"(token %cp) ]
  cleanupret from %cp unwind to caller
}
EOF_T

# 15. Must be rejected: the PHI node sits in a catchswitch block, which can
# hold no code at all.
mk reject_catchswitch << 'EOF_T'
define void @t(ptr addrspace(1) %v) gc "statepoint-example" personality ptr @__CxxFrameHandler3 {
entry:
  %e = call i32 @helix_late_encode(ptr addrspace(1) %v)
  invoke void @may_throw() to label %ok unwind label %dispatch
ok:
  ret void
dispatch:
  %r = phi i32 [ %e, %entry ]
  %cs = catchswitch within none [label %handler] unwind to caller
handler:
  %cp = catchpad within %cs [ptr null, i32 64, ptr null]
  call void @sink(i32 %r) [ "funclet"(token %cp) ]
  catchret from %cp to label %ok
}
EOF_T

# 16. Must be rejected: the PHI node reads the encode over a callbr edge,
# which cannot be split.
mk reject_callbr << 'EOF_T'
define i32 @t(ptr addrspace(1) %v) gc "statepoint-example" {
entry:
  %e = call i32 @helix_late_encode(ptr addrspace(1) %v)
  call void @safepoint()
  callbr void asm "", "!i"() to label %d [label %m]
d:
  br label %m
m:
  %r = phi i32 [ %e, %entry ], [ 7, %d ]
  ret i32 %r
}
EOF_T

# 17. Repeated work of the inlined helpers is merged between safepoints, and
# the heap base is read once, but each side of a safepoint encodes the pointer
# as it is there.
mk late_cse << 'EOF_T'
define i32 @t(ptr addrspace(1) %o, ptr addrspace(1) %v) gc "statepoint-example" {
entry:
  %slot = addrspacecast ptr addrspace(1) %o to ptr
  %e1 = call i32 @helix_late_encode(ptr addrspace(1) %v)
  store volatile i32 %e1, ptr %slot, align 4
  %e2 = call i32 @helix_late_encode(ptr addrspace(1) %v)
  store volatile i32 %e2, ptr %slot, align 4
  call void @safepoint()
  %slot2 = addrspacecast ptr addrspace(1) %o to ptr
  %e3 = call i32 @helix_late_encode(ptr addrspace(1) %v)
  store volatile i32 %e3, ptr %slot2, align 4
  %e4 = call i32 @helix_late_encode(ptr addrspace(1) %v)
  ret i32 %e4
}
EOF_T

# 18. Merging must not drop the pin of an object that is only reached through
# a raw pointer: nothing reads its relocation.
mk late_cse_pin << 'EOF_T'
declare void @use_raw(ptr)
define void @t(ptr %slot) gc "statepoint-example" {
entry:
  %e = load i32, ptr %slot, align 4
  %o = call ptr addrspace(1) @helix_late_decode(i32 %e)
  %f = getelementptr i8, ptr addrspace(1) %o, i64 16
  %raw = addrspacecast ptr addrspace(1) %f to ptr
  call void @use_raw(ptr %raw)
  ret void
}
EOF_T

# 19. A decode and the slow path of the read barrier leave the heap alone, as
# their attributes say: a field is not read again after them, but it is after
# a safepoint, and the decode stays on its side of it.
mk field_reuse << 'EOF_T'
declare ptr addrspace(1) @load_barrier(ptr addrspace(1), ptr) #3
declare void @sink64(i64)
define i64 @t(ptr addrspace(1) %o, i32 %e) gc "statepoint-example" {
entry:
  %f = getelementptr i8, ptr addrspace(1) %o, i64 8
  %n1 = load i64, ptr addrspace(1) %f, align 8
  %p = call ptr addrspace(1) @helix_late_decode(i32 %e)
  %slot = addrspacecast ptr addrspace(1) %o to ptr
  %q = call ptr addrspace(1) @load_barrier(ptr addrspace(1) %p, ptr %slot)
  %n2 = load i64, ptr addrspace(1) %f, align 8
  %s1 = add i64 %n1, %n2
  call void @safepoint()
  %n3 = load i64, ptr addrspace(1) %f, align 8
  %x = load i64, ptr addrspace(1) %q, align 8
  %s2 = add i64 %n3, %x
  %s3 = add i64 %s1, %s2
  ret i64 %s3
}
attributes #3 = { nounwind willreturn memory(inaccessiblemem: readwrite) "gc-leaf-function" }
EOF_T

# 20. `if (c) o.f = v; val r = getter(n); if (o.f == null) ...`: the getter only
# reads memory, so LLVM forwards the merged encode to the load after it. The
# null test may read the merged value there.
mk merged_null_test << 'EOF_T'
declare ptr addrspace(1) @alloc()
define ptr addrspace(1) @getter(ptr addrspace(1) %n) noinline gc "statepoint-example" {
entry:
  %s = getelementptr i8, ptr addrspace(1) %n, i64 8
  %slot = addrspacecast ptr addrspace(1) %s to ptr
  %e = load atomic i32, ptr %slot unordered, align 4
  %p = call ptr addrspace(1) @helix_late_decode(i32 %e)
  ret ptr addrspace(1) %p
}
define ptr addrspace(1) @t(i1 %c, ptr addrspace(1) %v, ptr addrspace(1) %n) gc "statepoint-example" {
entry:
  %o = call ptr addrspace(1) @alloc()
  %s = getelementptr i8, ptr addrspace(1) %o, i64 8
  %slot = addrspacecast ptr addrspace(1) %s to ptr
  br i1 %c, label %then, label %join
then:
  %e = call i32 @helix_late_encode(ptr addrspace(1) %v)
  store atomic i32 %e, ptr %slot unordered, align 4
  br label %join
join:
  %k = call ptr addrspace(1) @getter(ptr addrspace(1) %n)
  %x = load atomic i32, ptr %slot unordered, align 4
  %z = icmp eq i32 %x, 0
  %r = select i1 %z, ptr addrspace(1) null, ptr addrspace(1) %k
  ret ptr addrspace(1) %r
}
EOF_T

# 20b. The null test of a merged encode sunk below a safepoint.
mk merged_null_test_sunk << 'EOF_T'
define i32 @t(ptr addrspace(1) %v, i1 %c) gc "statepoint-example" {
entry:
  br i1 %c, label %a, label %m
a:
  %e1 = call i32 @helix_late_encode(ptr addrspace(1) %v)
  br label %m
m:
  %e = phi i32 [ %e1, %a ], [ 0, %entry ]
  call void @safepoint()
  %z = icmp eq i32 %e, 0
  %r = zext i1 %z to i32
  ret i32 %r
}
EOF_T

cat > "$WORK_DIR/check.py" << 'EOF_PY'
import re, sys
name, path = sys.argv[1], sys.argv[2]
text = open(path).read()
m = re.search(r'define [^\n]*@t\(.*?\n}\n', text, re.S)
if not m:
    sys.exit(f"{name}: function @t not found")
body = m.group(0)
lines = body.split('\n')

def fail(msg):
    sys.stderr.write(body)
    sys.exit(f"{name}: {msg}")

if '@helix_late_' in body:
    fail("helper call left in @t")

if name == 'no_gc':
    if 'inttoptr' not in body: fail("decode not inlined")
    sys.exit(0)

# Dataflow check over the textual IR: an i32/i64 SSA value defined before a
# statepoint in a block must not be used after it in the same block unless it
# is not a compressed value (derived from the load / the encode arithmetic).
sp = [i for i, l in enumerate(lines) if '@llvm.experimental.gc.statepoint' in l]
if not sp: fail("no statepoint emitted")
if 'gc.relocate' not in body and name != 'encode_phi_invoke' and \
        not name.startswith('merged_null_test'):
    fail("no gc.relocate emitted")

# SSA definitions of @t by name, and the references an encode is computed
# from: the origin of every `ptrtoint` operand, followed through casts, PHI
# nodes and selects down to gc.relocate results (named by the pointer they
# relocate), null, or anything else (reported as it is).
defs = {}
for l in lines:
    dm = re.match(r'\s*(%[\w.]+) = (.*)', l)
    if dm: defs[dm.group(1)] = dm.group(2)

def origins(v, seen=None):
    seen = set() if seen is None else seen
    if v in ('null', 'undef', 'poison', 'true', 'false') or v in seen:
        return set()
    seen.add(v)
    d = defs.get(v)
    if d is None: return {v}
    if 'gc.relocate' in d:
        cm = re.search(r';\s*\((%[\w.]+),\s*(%[\w.]+)\)', d)
        return {'reloc:' + cm.group(2)} if cm else {'reloc:?'}
    code = d.split(';')[0]
    if code.startswith('addrspacecast') or code.startswith('bitcast'):
        return origins(re.search(r'(%[\w.]+|null) to ', code).group(1), seen)
    if code.startswith('phi'):
        out = set()
        for inc in re.findall(r'\[\s*(%[\w.]+|null|undef|poison)\s*,', code):
            out |= origins(inc, seen)
        return out
    if code.startswith('select'):
        ops = re.findall(r'(%[\w.]+|null)', code.split(',', 1)[1])
        out = set()
        for o in ops: out |= origins(o, seen)
        return out
    return {v}

def encode_origins():
    res = []
    for l in lines:
        em = re.search(r'= ptrtoint ptr(?: addrspace\(1\))? (%[\w.]+) to', l)
        if em: res.append(origins(em.group(1)))
    return res

def first(pat):
    for i, l in enumerate(lines):
        if re.search(pat, l): return i
    return -1

if name == 'decode_sunk':
    if not (0 <= first(r'inttoptr') < sp[0]): fail("decode not before statepoint")
    ld = first(r'= load i32')
    e = re.match(r'\s*(%[\w.]+) = load i32', lines[ld]).group(1)
    for l in lines[sp[0] + 1:]:
        if re.search(re.escape(e) + r'\b', l): fail("compressed value used after statepoint")
elif name == 'encode_hoisted':
    if not (first(r'ptrtoint') > sp[0]): fail("encode not after statepoint")
    if first(r'ptrtoint') < first(r'gc.relocate'): fail("encode does not use relocated pointer")
elif name == 'round_trip':
    if 'inttoptr' in body or 'ptrtoint' in body: fail("round trip not folded")
elif name == 'copied':
    if not (0 <= first(r'inttoptr') < sp[0]): fail("decode not before statepoint")
    if not (first(r'ptrtoint') > sp[0]): fail("encode not after statepoint")
elif name == 'decode_phi':
    if body.count('inttoptr') != 2: fail("expected one decode per incoming value")
    blk_a = body.split('\na:')[1].split('\nb:')[0]
    if not (blk_a.index('inttoptr') < blk_a.index('gc.statepoint')): fail("decode in block a not before statepoint")
elif name == 'decode_phi_invoke':
    if body.count('inttoptr') != 2: fail("expected one decode per invoke")
    last = body[body.rindex('gc.statepoint'):]
    if 'inttoptr' in last: fail("decode left after the last safepoint")
elif name == 'encode_phi_invoke':
    after = body.split('invoke')[1]
    if 'ptrtoint' not in after: fail("encode not recomputed after the invoke")
elif name == 'encode_phi_invoke_single':
    if len(sp) != 2: fail("expected two statepoints")
    if body.count('ptrtoint') != 1: fail("expected one encode")
    if not (first(r'ptrtoint') > sp[1]): fail("encode not after the last statepoint")
    reloc = [i for i, l in enumerate(lines) if 'gc.relocate' in l]
    if not (reloc and first(r'ptrtoint') > reloc[-1]):
        fail("encode does not use the last relocated pointer")
elif name.startswith('encode_phi_landingpad'):
    if 'ptrtoint' in body.split('gc.statepoint')[0]:
        fail("encode left before the invoke safepoint")
    pad = body.split(' landingpad ', 1)[1]
    if 'ptrtoint' not in pad: fail("encode not recomputed below the landing pad")
    if not (0 <= pad.find('gc.relocate') < pad.index('ptrtoint')):
        fail("encode below the landing pad does not use a relocated pointer")
    want = 2 if name == 'encode_phi_landingpad_two' else 1
    if body.count('ptrtoint') != want: fail(f"expected {want} encode(s)")
    # Every encode reads relocated pointers only, and with two encodes each
    # one reads its own reference.
    got = encode_origins()
    for o in got:
        if not o or any(not x.startswith('reloc:%') for x in o):
            fail(f"an encode reads a pointer that was not relocated: {sorted(o)}")
    if name == 'encode_phi_landingpad_two':
        if sorted(sorted(o) for o in got) != [['reloc:%v'], ['reloc:%w']]:
            fail(f"the two encodes do not read their own references: {got}")
    if name == 'encode_phi_landingpad_again':
        if len(sp) != 2: fail("expected two statepoints")
        reloc = [i for i, l in enumerate(lines) if 'gc.relocate' in l]
        if not (first(r'ptrtoint') > sp[1] and first(r'ptrtoint') > reloc[-1]):
            fail("encode does not use the last relocated pointer")
    if name in ('encode_phi_landingpad', 'encode_phi_landingpad_again'):
        # One way into the pad: no flag to test, so no extra branch.
        if re.search(r'br i1 (true|false)', body) or ' phi i1 ' in body:
            fail("a flag test was left in a landing pad with one predecessor")
elif name == 'ptr_phi_landingpad':
    # Past the invoke, nothing may read the pointer from before it.
    for l in lines[sp[0] + 1:]:
        if re.search(r'%v(?![\w.])', l.split(';')[0]):
            fail("the landing pad reads a pointer that was not relocated")
elif name == 'encode_phi_switch':
    if 'ptrtoint' in body.split('gc.statepoint')[0]:
        fail("encode left before the safepoint")
    if body.count('ptrtoint') != 1: fail("expected one encode for both switch edges")
    if first(r'ptrtoint') < first(r'gc.relocate'): fail("encode does not use relocated pointer")
elif name == 'loop':
    hdr = body.split('\nh:')[0]
    if 'inttoptr' not in hdr: fail("decode not materialized before the loop")
    loop = body.split('\nh:')[1]
    if 'inttoptr' in loop: fail("decode left inside the loop")
elif name == 'late_cse':
    if len(re.findall(r'load i64', body)) != 1:
        fail("the heap base is not read exactly once")
    before, after = body.split('gc.statepoint')[0], body.split('gc.statepoint')[1]
    if before.count('ptrtoint') != 1 or after.count('ptrtoint') != 1:
        fail("expected one encode on each side of the safepoint")
    if encode_origins() != [{'%v'}, {'reloc:%v'}]:
        fail(f"encodes read the wrong pointers: {encode_origins()}")
elif name.startswith('merged_null_test'):
    if not re.search(r'icmp (eq|ne) i32 ', body): fail("null test gone")
elif name == 'field_reuse':
    before, after = body.split('gc.statepoint')[0], body.split('gc.statepoint')[1]
    if 'inttoptr' not in before or 'inttoptr' in after:
        fail("decode not on its side of the safepoint")
    if '@load_barrier' not in before: fail("read barrier moved or dropped")
    # The field, and the heap base of the decode.
    if len(re.findall(r'= load i64', before)) != 2:
        fail("the field is read again after a decode or a read barrier")
    if len(re.findall(r'= load i64', after)) != 2:
        fail("the field is not read again after the safepoint")
elif name == 'late_cse_pin':
    if '__helix_late_cse_reader' in text: fail("helper declaration left behind")
    if not re.search(r'gc\.statepoint.*"gc-live"\(ptr addrspace\(1\)', body):
        fail("the statepoint names no object")
EOF_PY

run_case() {
  name="$1"; level="$2"
  in_ll="$WORK_DIR/$name.ll"
  out_ll="$WORK_DIR/$name.$level.out.ll"
  "$OPT" -load-pass-plugin="$PLUGIN" -passes="default<$level>" -S "$in_ll" -o "$out_ll"
  "$OPT" -passes=verify -disable-output "$out_ll"
  python3 "$WORK_DIR/check.py" "$name" "$out_ll"
  if [ -x "$LLC" ]; then
    "$LLC" -O2 -filetype=obj "$out_ll" -o "$WORK_DIR/$name.$level.o"
  fi
}

run_all() {
  level="$1"
  for name in decode_sunk encode_hoisted round_trip copied decode_phi decode_phi_invoke \
      encode_phi_invoke encode_phi_invoke_single ptr_phi_landingpad encode_phi_landingpad \
      encode_phi_landingpad_again encode_phi_landingpad_shared encode_phi_landingpad_two encode_phi_switch \
      loop late_cse late_cse_pin merged_null_test merged_null_test_sunk \
      no_gc; do
    run_case "$name" "$level"
  done
}

run_all O0
run_all O2

# The same with the memory effects that the backend declares in bitcode.
for ll in "$WORK_DIR"/*.ll; do
  case "$ll" in *.out.ll) continue ;; esac
  sed 's/^\(attributes #[12] = { noinline nounwind willreturn\) /\1 memory(inaccessiblemem: read) /' \
    "$ll" > "$ll.tmp"
  mv "$ll.tmp" "$ll"
done
grep -q 'memory(inaccessiblemem: read) "helix-late-decode"' "$WORK_DIR/loop.ll"
run_all O2
run_case field_reuse O2

# The unrepairable cases must be a hard error with the pass's own message,
# neither silently accepted nor a crash somewhere else.
expect_reject() {
  name="$1"; message="$2"
  if "$OPT" -load-pass-plugin="$PLUGIN" -passes='default<O0>' -S \
      "$WORK_DIR/$name.ll" -o "$WORK_DIR/$name.out.ll" \
      2> "$WORK_DIR/$name.err"; then
    echo "error: $name was accepted" >&2
    exit 1
  fi
  if ! grep -q "$message" "$WORK_DIR/$name.err"; then
    echo "error: $name failed for another reason:" >&2
    cat "$WORK_DIR/$name.err" >&2
    exit 1
  fi
}

expect_reject reject_merged "live across a safepoint"
expect_reject reject_funclet_pad "exception pad that is not a landing pad"
expect_reject reject_catchswitch "exception pad that is not a landing pad"
expect_reject reject_callbr "PHI node over a callbr edge"

echo "test_late_compressed_refs: OK (LLVM $LLVM_MAJOR)"

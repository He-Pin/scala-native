#!/usr/bin/env sh
# What the statepoint rewrite produces: the values each statepoint records,
# the order of what it adds and the callee it passes on.
set -eu

SCRIPT_DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
LLVM_BIN="${LLVM_BIN:-/usr/lib/llvm-16/bin}"
LLVM_MAJOR="${LLVM_MAJOR:-16}"
OPT="$LLVM_BIN/opt"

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
trap 'rm -rf "$WORK_DIR"' EXIT

fail() {
  echo "FAIL: $1" >&2
  exit 1
}

run_case() {
  name="$1"
  in_ll="$WORK_DIR/$name.ll"
  out_ll="$WORK_DIR/$name.out.ll"
  "$OPT" -load-pass-plugin="$PLUGIN" -passes='default<O0>' -S "$in_ll" -o "$out_ll"
  "$OPT" -passes=verify -disable-output "$out_ll"
}

# The statepoint line that wraps a call to `callee` in case `name`.
statepoint_of() {
  grep -E "gc\.statepoint\.p0\(.*@$2[,)]" "$WORK_DIR/$1.out.ll" || true
}

# The "gc-live" operands of that statepoint, or nothing when it has none.
live_of() {
  statepoint_of "$1" "$2" | sed -n 's/.*"gc-live"(\(.*\)) \].*/\1/p'
}

expect_live() {
  got=$(live_of "$1" "$2")
  if [ "$got" != "$3" ]; then
    fail "$1: statepoint of @$2 records [$got], expected [$3]"
  fi
}

# ---------------------------------------------------------------------------
# A value is recorded only where it is needed after the call.
# ---------------------------------------------------------------------------
cat > "$WORK_DIR/straight_line.ll" << 'EOF'
target triple = "x86_64-pc-linux-gnu"

declare void @first(ptr addrspace(1))
declare void @second(ptr addrspace(1))
declare ptr addrspace(1) @make()
declare void @third()

define ptr addrspace(1) @straight_line(ptr addrspace(1) %only_arg, ptr addrspace(1) %kept) gc "statepoint-example" {
entry:
  ; %only_arg is an argument of this call and dead after it.
  call void @first(ptr addrspace(1) %only_arg)
  ; %kept is read for the last time by this call.
  call void @second(ptr addrspace(1) %kept)
  ; %late is defined after both calls above.
  %late = call ptr addrspace(1) @make()
  call void @third()
  ret ptr addrspace(1) %late
}
EOF

run_case straight_line
expect_live straight_line first 'ptr addrspace(1) %kept'
expect_live straight_line second ''
expect_live straight_line make ''
# The result of @make is live across @third, under its gc.result name.
live_of straight_line third | grep -Eq '^ptr addrspace\(1\) %late[0-9]*$' ||
  fail "straight_line: statepoint of @third does not record the result of @make"
echo "PASS: straight_line"

# ---------------------------------------------------------------------------
# Liveness follows branches: a value read on one arm only is recorded by the
# calls on the way to that read, and not on the other arm.
# ---------------------------------------------------------------------------
cat > "$WORK_DIR/branches.ll" << 'EOF'
target triple = "x86_64-pc-linux-gnu"

declare void @before()
declare void @on_left()
declare void @on_right()
declare void @after()
declare void @use(ptr addrspace(1))

define void @branches(i1 %c, ptr addrspace(1) %left_only, ptr addrspace(1) %both) gc "statepoint-example" {
entry:
  call void @before()
  br i1 %c, label %left, label %right
left:
  call void @on_left()
  call void @use(ptr addrspace(1) %left_only)
  br label %join
right:
  call void @on_right()
  br label %join
join:
  call void @after()
  call void @use(ptr addrspace(1) %both)
  ret void
}
EOF

run_case branches
expect_live branches before 'ptr addrspace(1) %left_only, ptr addrspace(1) %both'
live_of branches on_left | grep -q 'left_only' ||
  fail "branches: the left arm does not record %left_only"
live_of branches on_left | grep -q 'both' ||
  fail "branches: the left arm does not record %both"
if live_of branches on_right | grep -q 'left_only'; then
  fail "branches: the right arm records %left_only, which it never reads"
fi
live_of branches on_right | grep -q 'both' ||
  fail "branches: the right arm does not record %both"
if live_of branches after | grep -q 'left_only'; then
  fail "branches: %left_only is recorded after its last read"
fi
echo "PASS: branches"

# ---------------------------------------------------------------------------
# A value that a loop PHI reads on the back edge is live across the calls of
# the loop body, and so is a value read after the loop.
# ---------------------------------------------------------------------------
cat > "$WORK_DIR/loop.ll" << 'EOF'
target triple = "x86_64-pc-linux-gnu"

declare ptr addrspace(1) @next(ptr addrspace(1))
declare void @in_body()
declare void @use(ptr addrspace(1))

define void @loop(ptr addrspace(1) %start, ptr addrspace(1) %after_loop, i64 %n) gc "statepoint-example" {
entry:
  br label %head
head:
  %cur = phi ptr addrspace(1) [ %start, %entry ], [ %nxt, %body ]
  %i = phi i64 [ 0, %entry ], [ %i.next, %body ]
  %more = icmp ult i64 %i, %n
  br i1 %more, label %body, label %exit
body:
  %nxt = call ptr addrspace(1) @next(ptr addrspace(1) %cur)
  call void @in_body()
  %i.next = add i64 %i, 1
  br label %head
exit:
  call void @use(ptr addrspace(1) %after_loop)
  ret void
}
EOF

run_case loop
# %cur is dead after @next, %after_loop is live around the whole loop.
live_of loop next | grep -Eq '^ptr addrspace\(1\) %after_loop[0-9]*$' ||
  fail "loop: statepoint of @next records [$(live_of loop next)]"
live_of loop in_body | grep -q 'after_loop' ||
  fail "loop: the body does not record the value read after the loop"
live_of loop in_body | grep -Eq '%nxt[0-9]*' ||
  fail "loop: the body does not record the value the loop PHI reads"
if live_of loop in_body | grep -q '%cur'; then
  fail "loop: the body records the PHI it is about to replace"
fi
echo "PASS: loop"

# ---------------------------------------------------------------------------
# An invoke records the values of both edges, and relocates on each edge only
# the values that edge reads.
# ---------------------------------------------------------------------------
cat > "$WORK_DIR/invoke_edges.ll" << 'EOF'
target triple = "x86_64-pc-linux-gnu"

declare void @may_throw()
declare void @use(ptr addrspace(1))
declare i32 @personality(...)

define void @invoke_edges(ptr addrspace(1) %normal_only, ptr addrspace(1) %unwind_only, ptr addrspace(1) %unused) gc "statepoint-example" personality ptr @personality {
entry:
  invoke void @may_throw() to label %ok unwind label %lp
ok:
  call void @use(ptr addrspace(1) %normal_only)
  ret void
lp:
  %e = landingpad { ptr, i32 } cleanup
  call void @use(ptr addrspace(1) %unwind_only)
  ret void
}
EOF

run_case invoke_edges
expect_live invoke_edges may_throw \
  'ptr addrspace(1) %normal_only, ptr addrspace(1) %unwind_only'
grep -q '%normal_only.reloc = ' "$WORK_DIR/invoke_edges.out.ll" ||
  fail "invoke_edges: %normal_only is not relocated on the normal edge"
grep -q '%unwind_only.ureloc = ' "$WORK_DIR/invoke_edges.out.ll" ||
  fail "invoke_edges: %unwind_only is not relocated on the unwind edge"
if grep -q '%normal_only.ureloc = \|%unwind_only.reloc = ' \
  "$WORK_DIR/invoke_edges.out.ll"; then
  fail "invoke_edges: a value is relocated on the edge that does not read it"
fi
if grep -q 'unused.reloc\|unused.ureloc' "$WORK_DIR/invoke_edges.out.ll"; then
  fail "invoke_edges: a value nobody reads is relocated"
fi
echo "PASS: invoke_edges"

# ---------------------------------------------------------------------------
# A PHI of the normal destination reads its operand on the edge, so the value
# is live across the invoke on that edge alone.
# ---------------------------------------------------------------------------
cat > "$WORK_DIR/invoke_phi_edge.ll" << 'EOF'
target triple = "x86_64-pc-linux-gnu"

declare void @may_throw()
declare void @use(ptr addrspace(1))
declare i32 @personality(...)

define void @invoke_phi_edge(i1 %c, ptr addrspace(1) %via_phi, ptr addrspace(1) %other) gc "statepoint-example" personality ptr @personality {
entry:
  br i1 %c, label %try, label %join
try:
  invoke void @may_throw() to label %join unwind label %lp
join:
  %p = phi ptr addrspace(1) [ %via_phi, %try ], [ %other, %entry ]
  call void @use(ptr addrspace(1) %p)
  ret void
lp:
  %e = landingpad { ptr, i32 } cleanup
  ret void
}
EOF

run_case invoke_phi_edge
expect_live invoke_phi_edge may_throw 'ptr addrspace(1) %via_phi'
grep -q '%via_phi.reloc = ' "$WORK_DIR/invoke_phi_edge.out.ll" ||
  fail "invoke_phi_edge: the PHI operand is not relocated on the normal edge"
if grep -q 'ureloc' "$WORK_DIR/invoke_phi_edge.out.ll"; then
  fail "invoke_phi_edge: a value is relocated on the unwind edge"
fi
echo "PASS: invoke_phi_edge"

# ---------------------------------------------------------------------------
# The rewrite gives the same output on every run: the order of the PHIs it
# adds must not depend on where the values sit in memory.
# ---------------------------------------------------------------------------
cat > "$WORK_DIR/stable_order.ll" << 'EOF'
target triple = "x86_64-pc-linux-gnu"

declare void @poll()
declare void @use(ptr addrspace(1))

define void @stable_order(ptr addrspace(1) %a, ptr addrspace(1) %b, ptr addrspace(1) %c, ptr addrspace(1) %d, ptr addrspace(1) %e, ptr addrspace(1) %f, i64 %n) gc "statepoint-example" {
entry:
  br label %head
head:
  %i = phi i64 [ 0, %entry ], [ %i.next, %body ]
  %more = icmp ult i64 %i, %n
  br i1 %more, label %body, label %exit
body:
  call void @poll()
  %i.next = add i64 %i, 1
  br label %head
exit:
  call void @use(ptr addrspace(1) %f)
  call void @use(ptr addrspace(1) %e)
  call void @use(ptr addrspace(1) %d)
  call void @use(ptr addrspace(1) %c)
  call void @use(ptr addrspace(1) %b)
  call void @use(ptr addrspace(1) %a)
  ret void
}
EOF

run_case stable_order
# One PHI per value at the loop head, in the order the values are recorded.
PHIS=$(sed -n '/^head:/,/^body:/p' "$WORK_DIR/stable_order.out.ll" |
  sed -n 's/.*phi ptr addrspace(1) .*%\([a-f]\)\.reloc.*/\1/p' | tr -d '\n')
case "$PHIS" in
abcdef | fedcba) ;;
*) fail "stable_order: loop PHIs come in the order [$PHIS]" ;;
esac
i=0
while [ "$i" -lt 5 ]; do
  "$OPT" -load-pass-plugin="$PLUGIN" -passes='default<O0>' -S \
    "$WORK_DIR/stable_order.ll" -o "$WORK_DIR/stable_order.again.ll"
  cmp -s "$WORK_DIR/stable_order.out.ll" "$WORK_DIR/stable_order.again.ll" ||
    fail "stable_order: two runs give different output"
  i=$((i + 1))
done
echo "PASS: stable_order"

# ---------------------------------------------------------------------------
# Codegen calls a method that no reachable class implements through a null of
# the GC address space. The statepoint takes a plain pointer as its callee.
# ---------------------------------------------------------------------------
cat > "$WORK_DIR/gc_space_callee.ll" << 'EOF'
target triple = "x86_64-pc-linux-gnu"

declare void @use(ptr addrspace(1))
declare i32 @personality(...)

define ptr addrspace(1) @null_callee_call(ptr addrspace(1) %recv, ptr addrspace(1) %keep) gc "statepoint-example" {
entry:
  %r = call addrspace(1) ptr addrspace(1) null(ptr addrspace(1) %recv)
  call void @use(ptr addrspace(1) %keep)
  ret ptr addrspace(1) %r
}

define ptr addrspace(1) @null_callee_invoke(ptr addrspace(1) %recv, ptr addrspace(1) %keep) gc "statepoint-example" personality ptr @personality {
entry:
  %r = invoke addrspace(1) ptr addrspace(1) null(ptr addrspace(1) %recv)
          to label %ok unwind label %lp
ok:
  call void @use(ptr addrspace(1) %keep)
  ret ptr addrspace(1) %r
lp:
  %e = landingpad { ptr, i32 } cleanup
  call void @use(ptr addrspace(1) %keep)
  ret ptr addrspace(1) null
}

define void @value_callee(ptr addrspace(1) %fn, ptr addrspace(1) %keep) gc "statepoint-example" {
entry:
  call addrspace(1) void %fn(ptr addrspace(1) %keep)
  call void @use(ptr addrspace(1) %keep)
  ret void
}
EOF

# run_case verifies the output, which is what fails without the cast.
run_case gc_space_callee
COUNT=$(grep -c 'gc\.statepoint\.p0(i64 [0-9]*, i32 0, ptr elementtype(ptr addrspace(1) (ptr addrspace(1))) null,' \
  "$WORK_DIR/gc_space_callee.out.ll")
[ "$COUNT" = 2 ] ||
  fail "gc_space_callee: expected 2 statepoints with a plain null callee, got $COUNT"
if grep -q 'ptr addrspace(1) elementtype' "$WORK_DIR/gc_space_callee.out.ll"; then
  fail "gc_space_callee: a statepoint still has a callee of the GC address space"
fi
grep -q 'addrspacecast ptr addrspace(1) %fn to ptr' \
  "$WORK_DIR/gc_space_callee.out.ll" ||
  fail "gc_space_callee: a callee held in a GC-space value is not cast"
echo "PASS: gc_space_callee"

# ---------------------------------------------------------------------------
# The base of a derived value is relocated along with it, also when nothing
# reads the base itself. The next statepoint names the base again, and would
# otherwise name the address the object had before the previous collection.
# ---------------------------------------------------------------------------
cat > "$WORK_DIR/derived_base.ll" << 'EOF'
target triple = "x86_64-pc-linux-gnu"

declare void @first()
declare void @second()
declare void @third()
declare i32 @personality(...)

define ptr addrspace(1) @base_calls(ptr addrspace(1) %obj) gc "statepoint-example" {
entry:
  %field = getelementptr i8, ptr addrspace(1) %obj, i64 16
  call void @first()
  call void @second()
  call void @third()
  ret ptr addrspace(1) %field
}

define ptr addrspace(1) @base_same_address(ptr addrspace(1) %obj) gc "statepoint-example" {
entry:
  %same = bitcast ptr addrspace(1) %obj to ptr addrspace(1)
  call void @first()
  call void @second()
  ret ptr addrspace(1) %same
}

define ptr addrspace(1) @base_loop(ptr addrspace(1) %obj, i32 %n) gc "statepoint-example" {
entry:
  %field = getelementptr i8, ptr addrspace(1) %obj, i64 16
  br label %loop
loop:
  %i = phi i32 [ 0, %entry ], [ %i1, %loop ]
  call void @first()
  %i1 = add i32 %i, 1
  %more = icmp slt i32 %i1, %n
  br i1 %more, label %loop, label %done
done:
  ret ptr addrspace(1) %field
}

define ptr addrspace(1) @base_invoke(ptr addrspace(1) %obj) gc "statepoint-example" personality ptr @personality {
entry:
  %field = getelementptr i8, ptr addrspace(1) %obj, i64 16
  invoke void @first()
          to label %ok unwind label %lp
ok:
  call void @second()
  ret ptr addrspace(1) %field
lp:
  %e = landingpad { ptr, i32 } cleanup
  call void @third()
  ret ptr addrspace(1) %field
}
EOF
run_case derived_base
base_body() {
  sed -n "/^define .*@$1(/,/^}/p" "$WORK_DIR/derived_base.out.ll"
}
for fn in base_calls base_same_address base_invoke; do
  # %obj is a root of the statepoint that is reached first and of no other.
  COUNT=$(base_body "$fn" | grep -c '"gc-live"(.*%obj[,)]' || true)
  [ "$COUNT" = 1 ] ||
    fail "derived_base: $fn names the unrelocated base at $COUNT statepoints"
done
base_body base_loop | grep -q ' = phi ptr addrspace(1) .*%obj' ||
  fail "derived_base: base_loop does not carry the relocated base around"
if base_body base_loop | grep -q '"gc-live"(.*%obj[,)]'; then
  fail "derived_base: base_loop names the unrelocated base in the loop"
fi
echo "PASS: derived_base"

# ---------------------------------------------------------------------------
# Unoptimized code keeps mutable references in stack slots. The plugin turns
# the slots into values, so that a reference held in one is a root. A function
# with a slot whose address escapes is left without statepoints instead.
# ---------------------------------------------------------------------------
cat > "$WORK_DIR/ref_slots.ll" << 'EOF'
target triple = "x86_64-pc-linux-gnu"

declare void @use(ptr addrspace(1))
declare void @take_slot(ptr)

define ptr addrspace(1) @var_across(ptr addrspace(1) %a, ptr addrspace(1) %b, i1 %c) gc "statepoint-example" {
entry:
  %var = alloca ptr addrspace(1)
  store ptr addrspace(1) %a, ptr %var
  br i1 %c, label %set, label %join
set:
  store ptr addrspace(1) %b, ptr %var
  br label %join
join:
  call void @use(ptr addrspace(1) null)
  %v = load ptr addrspace(1), ptr %var
  ret ptr addrspace(1) %v
}

define ptr addrspace(1) @var_unset(ptr addrspace(1) %a, i1 %c) gc "statepoint-example" {
entry:
  %var = alloca ptr addrspace(1)
  br i1 %c, label %set, label %join
set:
  store ptr addrspace(1) %a, ptr %var
  br label %join
join:
  call void @use(ptr addrspace(1) null)
  %v = load ptr addrspace(1), ptr %var
  ret ptr addrspace(1) %v
}

define ptr addrspace(1) @var_escapes(ptr addrspace(1) %a) gc "statepoint-example" {
entry:
  %var = alloca ptr addrspace(1)
  store ptr addrspace(1) %a, ptr %var
  call void @take_slot(ptr %var)
  %v = load ptr addrspace(1), ptr %var
  ret ptr addrspace(1) %v
}

define ptr addrspace(1) @unset_ref_merged(ptr addrspace(1) %a, i1 %c) gc "statepoint-example" {
entry:
  br i1 %c, label %set, label %join
set:
  br label %join
join:
  %p = phi ptr addrspace(1) [ %a, %set ], [ poison, %entry ]
  %q = phi ptr addrspace(1) [ undef, %set ], [ %a, %entry ]
  %f = freeze ptr addrspace(1) poison
  call void @use(ptr addrspace(1) %f)
  br i1 %c, label %one, label %two
one:
  ret ptr addrspace(1) %p
two:
  ret ptr addrspace(1) %q
}

define i64 @unset_raw_merged(ptr %s, i32 %e, i1 %c) gc "statepoint-example" {
entry:
  br i1 %c, label %set, label %join
set:
  br label %join
join:
  %n = phi i32 [ %e, %set ], [ poison, %entry ]
  %r = phi ptr [ %s, %set ], [ undef, %entry ]
  %w = zext i32 %n to i64
  %a = shl i64 %w, 3
  %p = inttoptr i64 %a to ptr addrspace(1)
  %q = addrspacecast ptr %r to ptr addrspace(1)
  call void @use(ptr addrspace(1) %q)
  %x = load i64, ptr addrspace(1) %p, align 8
  ret i64 %x
}
EOF
run_case ref_slots
body_of() {
  sed -n "/^define .*@$1(/,/^}/p" "$WORK_DIR/ref_slots.out.ll"
}
for fn in var_across var_unset; do
  BODY=$(body_of "$fn")
  case "$BODY" in
  *alloca*) fail "ref_slots: $fn still has its stack slot" ;;
  *undef* | *poison*) fail "ref_slots: $fn has an undefined reference" ;;
  esac
  printf '%s\n' "$BODY" | grep -q '"gc-live"(ptr addrspace(1) %' ||
    fail "ref_slots: $fn has no root at the call"
  RET=$(printf '%s\n' "$BODY" | sed -n 's/^ *ret ptr addrspace(1) \(%.*\)$/\1/p')
  printf '%s\n' "$BODY" | grep -q "^ *$RET = .*gc\.relocate" ||
    fail "ref_slots: $fn does not return the relocated reference"
done
BODY=$(body_of unset_ref_merged)$(body_of unset_raw_merged)
case "$BODY" in
*undef* | *poison*) fail "ref_slots: an undefined reference is left" ;;
esac
printf '%s\n' "$BODY" | grep -q '"gc-live"(ptr addrspace(1) %[pq], ptr addrspace(1) %[pq])' ||
  fail "ref_slots: unset_ref_merged does not have both merges as roots"
body_of var_across | grep -q ' = phi ptr addrspace(1)' ||
  fail "ref_slots: var_across does not merge the values of the slot"
BODY=$(body_of var_escapes)
printf '%s\n' "$BODY" |
  grep -q 'gc\.statepoint.*"deopt"(ptr %var, i64 0, i64 1)' ||
  fail "ref_slots: var_escapes does not list its slot"
echo "PASS: ref_slots"

echo "ALL PASS"

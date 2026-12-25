#!/usr/bin/env sh
# What the statepoint rewrite produces: the order of what it adds.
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

echo "ALL PASS"

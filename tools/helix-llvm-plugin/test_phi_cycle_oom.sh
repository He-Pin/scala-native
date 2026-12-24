#!/usr/bin/env sh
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

cat > "$WORK_DIR/derived_cycle.ll" << 'EOF'
target triple = "x86_64-pc-linux-gnu"

declare void @safepoint()

define void @test_derived_phi_cycle(ptr addrspace(1) %init, i1 %cond) gc "statepoint-example" {
entry:
  br label %loop1

loop1:
  %phiA = phi ptr addrspace(1) [ %init, %entry ], [ %phiB, %loop2 ]
  call void @safepoint()
  br label %loop2

loop2:
  %phiB = phi ptr addrspace(1) [ %phiA, %loop1 ], [ %gep, %loop2 ]
  %gep = getelementptr inbounds i8, ptr addrspace(1) %phiB, i64 8
  br i1 %cond, label %loop2, label %loop1
}
EOF

cat > "$WORK_DIR/pure_cycle.ll" << 'EOF'
target triple = "x86_64-pc-linux-gnu"

declare void @safepoint()

define void @test_pure_phi_cycle(ptr addrspace(1) %init, i1 %cond) gc "statepoint-example" {
entry:
  br label %loop1

loop1:
  %phiA = phi ptr addrspace(1) [ %init, %entry ], [ %phiB, %loop2 ]
  call void @safepoint()
  br label %loop2

loop2:
  %phiB = phi ptr addrspace(1) [ %phiA, %loop1 ], [ %phiA, %loop2 ]
  br i1 %cond, label %loop2, label %loop1
}
EOF

cat > "$WORK_DIR/select_diamond_cycle.ll" << 'EOF'
target triple = "x86_64-pc-linux-gnu"

declare void @safepoint()

define void @test_select_diamond_cycle(ptr addrspace(1) %init, i1 %c0, i1 %c1) gc "statepoint-example" {
entry:
  br label %loop

loop:
  %p = phi ptr addrspace(1) [ %init, %entry ], [ %s24, %loop ]
  %g = getelementptr inbounds i8, ptr addrspace(1) %p, i64 8
  %s0 = select i1 %c0, ptr addrspace(1) %p, ptr addrspace(1) %g
  %s1 = select i1 %c1, ptr addrspace(1) %s0, ptr addrspace(1) %s0
  %s2 = select i1 %c0, ptr addrspace(1) %s1, ptr addrspace(1) %s1
  %s3 = select i1 %c1, ptr addrspace(1) %s2, ptr addrspace(1) %s2
  %s4 = select i1 %c0, ptr addrspace(1) %s3, ptr addrspace(1) %s3
  %s5 = select i1 %c1, ptr addrspace(1) %s4, ptr addrspace(1) %s4
  %s6 = select i1 %c0, ptr addrspace(1) %s5, ptr addrspace(1) %s5
  %s7 = select i1 %c1, ptr addrspace(1) %s6, ptr addrspace(1) %s6
  %s8 = select i1 %c0, ptr addrspace(1) %s7, ptr addrspace(1) %s7
  %s9 = select i1 %c1, ptr addrspace(1) %s8, ptr addrspace(1) %s8
  %s10 = select i1 %c0, ptr addrspace(1) %s9, ptr addrspace(1) %s9
  %s11 = select i1 %c1, ptr addrspace(1) %s10, ptr addrspace(1) %s10
  %s12 = select i1 %c0, ptr addrspace(1) %s11, ptr addrspace(1) %s11
  %s13 = select i1 %c1, ptr addrspace(1) %s12, ptr addrspace(1) %s12
  %s14 = select i1 %c0, ptr addrspace(1) %s13, ptr addrspace(1) %s13
  %s15 = select i1 %c1, ptr addrspace(1) %s14, ptr addrspace(1) %s14
  %s16 = select i1 %c0, ptr addrspace(1) %s15, ptr addrspace(1) %s15
  %s17 = select i1 %c1, ptr addrspace(1) %s16, ptr addrspace(1) %s16
  %s18 = select i1 %c0, ptr addrspace(1) %s17, ptr addrspace(1) %s17
  %s19 = select i1 %c1, ptr addrspace(1) %s18, ptr addrspace(1) %s18
  %s20 = select i1 %c0, ptr addrspace(1) %s19, ptr addrspace(1) %s19
  %s21 = select i1 %c1, ptr addrspace(1) %s20, ptr addrspace(1) %s20
  %s22 = select i1 %c0, ptr addrspace(1) %s21, ptr addrspace(1) %s21
  %s23 = select i1 %c1, ptr addrspace(1) %s22, ptr addrspace(1) %s22
  %s24 = select i1 %c0, ptr addrspace(1) %s23, ptr addrspace(1) %s23
  call void @safepoint()
  br i1 %c0, label %loop, label %exit

exit:
  ret void
}
EOF

cat > "$WORK_DIR/nested_callmemo_cycle.ll" << 'EOF'
target triple = "x86_64-pc-linux-gnu"

declare void @safepoint()

define void @test_nested_callmemo_cycle(ptr addrspace(1) %init, i1 %c0, i1 %c1) gc "statepoint-example" {
entry:
  br label %outer

outer:
  %pA = phi ptr addrspace(1) [ %init, %entry ], [ %sel_top, %outer_latch ]
  call void @safepoint()
  br label %inner

inner:
  %pB = phi ptr addrspace(1) [ %pA, %outer ], [ %pB_gep, %inner ]
  %pB_gep = getelementptr inbounds i8, ptr addrspace(1) %pB, i64 16
  br i1 %c0, label %inner, label %outer_latch

outer_latch:
  %sel_l = select i1 %c0, ptr addrspace(1) %pB, ptr addrspace(1) %pA
  %sel_r = select i1 %c1, ptr addrspace(1) %pB, ptr addrspace(1) %pA
  %sel_top = select i1 %c0, ptr addrspace(1) %sel_l, ptr addrspace(1) %sel_r
  br i1 %c1, label %outer, label %exit

exit:
  ret void
}
EOF

cat > "$WORK_DIR/select_only_cycle.ll" << 'EOF'
target triple = "x86_64-pc-linux-gnu"

declare void @safepoint()

define void @test_select_only_cycle(ptr addrspace(1) %arg, i1 %c) gc "statepoint-example" {
entry:
  %g = getelementptr inbounds i8, ptr addrspace(1) %arg, i64 8
  call void @safepoint()
  br label %exit

unreachable_cycle:
  %s1 = select i1 %c, ptr addrspace(1) %s2, ptr addrspace(1) %g
  %s2 = select i1 %c, ptr addrspace(1) %s1, ptr addrspace(1) %arg
  br label %unreachable_cycle

exit:
  ret void
}
EOF

run_case() {
  name="$1"
  in_ll="$WORK_DIR/$name.ll"
  out_ll="$WORK_DIR/$name.out.ll"
  (
    ulimit -v 524288
    timeout 10 "$OPT" -load-pass-plugin="$PLUGIN" -passes='default<O0>' -S "$in_ll" -o "$out_ll"
  )
  "$OPT" -passes=verify -disable-output "$out_ll"
  if ! grep -q 'llvm.experimental.gc.statepoint' "$out_ll"; then
    echo "FAIL: $name missing llvm.experimental.gc.statepoint" >&2
    exit 1
  fi
  if [ "$name" != "select_only_cycle" ] && ! grep -q 'llvm.experimental.gc.relocate' "$out_ll"; then
    echo "FAIL: $name missing llvm.experimental.gc.relocate" >&2
    exit 1
  fi
  if grep -q '\.base\.base' "$out_ll"; then
    echo "FAIL: $name produced nested .base.base PHIs" >&2
    exit 1
  fi
  echo "PASS: $name"
}

run_case derived_cycle
run_case pure_cycle
if grep -q '\.base' "$WORK_DIR/pure_cycle.out.ll"; then
  echo "FAIL: pure_cycle created unnecessary .base PHI" >&2
  exit 1
fi
run_case select_diamond_cycle
run_case nested_callmemo_cycle
run_case select_only_cycle
echo "ALL PASS"

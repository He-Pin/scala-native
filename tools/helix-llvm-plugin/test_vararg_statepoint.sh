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

cat > "$WORK_DIR/syscall_direct.ll" << 'EOF'
target triple = "x86_64-pc-linux-gnu"

declare i64 @syscall(i64, ...)

define i64 @test_syscall_direct(ptr addrspace(1) %a, ptr addrspace(1) %b) #0 gc "statepoint-example" {
entry:
  %tid = call i64 (i64, ...) @syscall(i64 186)
  %va = load i64, ptr addrspace(1) %a
  %vb = load i64, ptr addrspace(1) %b
  %s1 = add i64 %tid, %va
  %s2 = add i64 %s1, %vb
  ret i64 %s2
}

attributes #0 = { uwtable "frame-pointer"="all" }
EOF

cat > "$WORK_DIR/printf_fp_args.ll" << 'EOF'
target triple = "x86_64-pc-linux-gnu"

declare i32 @printf(ptr, ...)

define i32 @test_printf_fp(ptr addrspace(1) %obj, ptr %fmt, double %d, i64 %n) gc "statepoint-example" {
entry:
  %r = call i32 (ptr, ...) @printf(ptr %fmt, double %d, i64 %n)
  %v = load i32, ptr addrspace(1) %obj
  %sum = add i32 %r, %v
  ret i32 %sum
}
EOF

cat > "$WORK_DIR/indirect_vararg.ll" << 'EOF'
target triple = "x86_64-pc-linux-gnu"

define i64 @test_indirect_vararg(ptr %fn, ptr addrspace(1) %obj, i64 %x) gc "statepoint-example" {
entry:
  %r = call i64 (i64, ...) %fn(i64 %x, i64 42)
  %v = load i64, ptr addrspace(1) %obj
  %sum = add i64 %r, %v
  ret i64 %sum
}
EOF

cat > "$WORK_DIR/indirect_vararg_abi_attrs.ll" << 'EOF'
target triple = "x86_64-pc-linux-gnu"

%pair = type { i64, i64 }

define i32 @test_indirect_abi_attrs(ptr %fn, ptr %p, i8 zeroext %flag, i16 signext %tag, ptr addrspace(1) %obj) gc "statepoint-example" {
entry:
  %r = call i32 (ptr, i8, i16, ...) %fn(ptr byval(%pair) align 8 %p, i8 zeroext %flag, i16 signext %tag, i64 99)
  %v = load i32, ptr addrspace(1) %obj
  %sum = add i32 %r, %v
  ret i32 %sum
}
EOF

cat > "$WORK_DIR/zero_arg_vararg.ll" << 'EOF'
target triple = "x86_64-pc-linux-gnu"

declare i32 @foo(...)

define i32 @test_zero_arg_vararg(ptr addrspace(1) %obj) gc "statepoint-example" {
entry:
  %r = call i32 (...) @foo()
  %v = load i32, ptr addrspace(1) %obj
  %sum = add i32 %r, %v
  ret i32 %sum
}
EOF

cat > "$WORK_DIR/gc_ptr_arg_vararg.ll" << 'EOF'
target triple = "x86_64-pc-linux-gnu"

declare i64 @take_gc_vararg(ptr addrspace(1), ...)

define i64 @test_gc_ptr_arg(ptr addrspace(1) %obj) gc "statepoint-example" {
entry:
  %r = call i64 (ptr addrspace(1), ...) @take_gc_vararg(ptr addrspace(1) %obj, i32 7)
  %v = load i64, ptr addrspace(1) %obj
  %sum = add i64 %r, %v
  ret i64 %sum
}
EOF

cat > "$WORK_DIR/invoke_vararg.ll" << 'EOF'
target triple = "x86_64-pc-linux-gnu"

declare i32 @__gxx_personality_v0(...)
declare i64 @syscall(i64, ...)

define i64 @test_invoke_vararg(ptr addrspace(1) %obj) gc "statepoint-example" personality ptr @__gxx_personality_v0 {
entry:
  %tid = invoke i64 (i64, ...) @syscall(i64 186)
          to label %cont unwind label %lpad

cont:
  %v = load i64, ptr addrspace(1) %obj
  %sum = add i64 %tid, %v
  ret i64 %sum

lpad:
  %lp = landingpad { ptr, i32 }
          cleanup
  ret i64 -1
}
EOF

cat > "$WORK_DIR/void_vararg.ll" << 'EOF'
target triple = "x86_64-pc-linux-gnu"

declare void @log_vararg(i32, ...)

define i64 @test_void_vararg(ptr addrspace(1) %obj) gc "statepoint-example" {
entry:
  call void (i32, ...) @log_vararg(i32 7)
  %v = load i64, ptr addrspace(1) %obj
  ret i64 %v
}
EOF

cat > "$WORK_DIR/leaf_vararg.ll" << 'EOF'
target triple = "x86_64-pc-linux-gnu"

declare i64 @syscall(i64, ...) #0

define i64 @test_leaf_vararg(ptr addrspace(1) %obj) gc "statepoint-example" {
entry:
  %tid = call i64 (i64, ...) @syscall(i64 186)
  %v = load i64, ptr addrspace(1) %obj
  %sum = add i64 %tid, %v
  ret i64 %sum
}

attributes #0 = { "gc-leaf-function" }
EOF

run_case() {
  name="$1"
  in_ll="$WORK_DIR/$name.ll"
  out_ll="$WORK_DIR/$name.out.ll"
  "$OPT" -load-pass-plugin="$PLUGIN" -passes='default<O0>' -S "$in_ll" -o "$out_ll"
  "$OPT" -passes=verify -disable-output "$out_ll"
}

run_case syscall_direct
grep -Eq 'llvm\.experimental\.gc\.statepoint\.p0.*@__helix_vararg_thunk\.0' "$WORK_DIR/syscall_direct.out.ll"
grep -q 'llvm.experimental.gc.result.i64' "$WORK_DIR/syscall_direct.out.ll"
grep -q 'llvm.experimental.gc.relocate' "$WORK_DIR/syscall_direct.out.ll"
grep -q 'call i64 (i64, ...) @syscall(i64' "$WORK_DIR/syscall_direct.out.ll"
# Verify uwtable and frame-pointer propagation from caller onto ThunkFn
grep -Eq 'define private i64 @__helix_vararg_thunk\.0\(i64 %0\) #[0-9]+' "$WORK_DIR/syscall_direct.out.ll"
THUNK_ATTR_ID=$(sed -n 's/.*@__helix_vararg_thunk\.0([^)]*) #\([0-9][0-9]*\).*/\1/p' "$WORK_DIR/syscall_direct.out.ll")
test -n "$THUNK_ATTR_ID"
grep -Eq "^attributes #$THUNK_ATTR_ID = .*noinline.*uwtable.*\"frame-pointer\"=\"all\"" "$WORK_DIR/syscall_direct.out.ll"
echo "PASS: syscall_direct"

run_case printf_fp_args
grep -Eq 'llvm\.experimental\.gc\.statepoint\.p0.*@__helix_vararg_thunk\.0' "$WORK_DIR/printf_fp_args.out.ll"
grep -q 'call i32 (ptr, ...) @printf(' "$WORK_DIR/printf_fp_args.out.ll"
grep -q 'llvm.experimental.gc.result.i32' "$WORK_DIR/printf_fp_args.out.ll"
echo "PASS: printf_fp_args"

run_case indirect_vararg
# Verify %fn is appended as the last fixed param and numCallArgs == 3
grep -Eq 'define private i64 @__helix_vararg_thunk\.0\(i64 %0, i64 %1, ptr %2\)' "$WORK_DIR/indirect_vararg.out.ll"
grep -Eq 'llvm\.experimental\.gc\.statepoint\.p0.*@__helix_vararg_thunk\.0.*i32 3, i32 0, i64 %x, i64 42, ptr %fn' "$WORK_DIR/indirect_vararg.out.ll"
grep -q 'call i64 (i64, ...) %2(i64 %0, i64 %1)' "$WORK_DIR/indirect_vararg.out.ll"
grep -q 'llvm.experimental.gc.result.i64' "$WORK_DIR/indirect_vararg.out.ll"
echo "PASS: indirect_vararg"

run_case indirect_vararg_abi_attrs
# Verify byval/align stays at arg 0, zeroext at arg 1, signext at arg 2, callee ptr at arg 4, numCallArgs == 5
grep -Eq 'define private i32 @__helix_vararg_thunk\.0\(ptr byval\(%pair\) align 8 %0, i8 zeroext %1, i16 signext %2, i64 %3, ptr %4\)' "$WORK_DIR/indirect_vararg_abi_attrs.out.ll"
grep -Eq 'llvm\.experimental\.gc\.statepoint\.p0.*@__helix_vararg_thunk\.0.*i32 5, i32 0,' "$WORK_DIR/indirect_vararg_abi_attrs.out.ll"
grep -Eq 'call i32 \(ptr, i8, i16, \.\.\.\) %4\(ptr byval\(%pair\) align 8 %0, i8 zeroext %1, i16 signext %2, i64 %3\)' "$WORK_DIR/indirect_vararg_abi_attrs.out.ll"
echo "PASS: indirect_vararg_abi_attrs"

run_case zero_arg_vararg
grep -Eq 'define private i32 @__helix_vararg_thunk\.0\(\)' "$WORK_DIR/zero_arg_vararg.out.ll"
grep -Eq 'llvm\.experimental\.gc\.statepoint\.p0.*@__helix_vararg_thunk\.0.*i32 0, i32 0,' "$WORK_DIR/zero_arg_vararg.out.ll"
grep -q 'call i32 (...) @foo()' "$WORK_DIR/zero_arg_vararg.out.ll"
grep -q 'llvm.experimental.gc.result.i32' "$WORK_DIR/zero_arg_vararg.out.ll"
echo "PASS: zero_arg_vararg"

run_case gc_ptr_arg_vararg
grep -Eq 'define private i64 @__helix_vararg_thunk\.0\(ptr addrspace\(1\) %0, i32 %1\)' "$WORK_DIR/gc_ptr_arg_vararg.out.ll"
grep -Eq 'llvm\.experimental\.gc\.statepoint\.p0.*@__helix_vararg_thunk\.0.*i32 2, i32 0, ptr addrspace\(1\) %obj, i32 7' "$WORK_DIR/gc_ptr_arg_vararg.out.ll"
grep -q 'call i64 (ptr addrspace(1), ...) @take_gc_vararg(ptr addrspace(1) %0, i32 %1)' "$WORK_DIR/gc_ptr_arg_vararg.out.ll"
grep -q 'llvm.experimental.gc.relocate' "$WORK_DIR/gc_ptr_arg_vararg.out.ll"
echo "PASS: gc_ptr_arg_vararg"

run_case invoke_vararg
grep -Eq 'invoke token.*llvm\.experimental\.gc\.statepoint\.p0.*@__helix_vararg_thunk\.0' "$WORK_DIR/invoke_vararg.out.ll"
grep -q 'llvm.experimental.gc.result.i64' "$WORK_DIR/invoke_vararg.out.ll"
grep -q 'llvm.experimental.gc.relocate' "$WORK_DIR/invoke_vararg.out.ll"
echo "PASS: invoke_vararg"

run_case void_vararg
grep -q 'llvm.experimental.gc.statepoint' "$WORK_DIR/void_vararg.out.ll"
if grep -q '@__helix_vararg_thunk\.' "$WORK_DIR/void_vararg.out.ll"; then
  echo "FAIL: void_vararg should not emit thunk" >&2
  exit 1
fi
echo "PASS: void_vararg"

run_case leaf_vararg
if grep -q 'llvm.experimental.gc.statepoint' "$WORK_DIR/leaf_vararg.out.ll"; then
  echo "FAIL: leaf_vararg should not emit statepoint" >&2
  exit 1
fi
if grep -q '@__helix_vararg_thunk\.' "$WORK_DIR/leaf_vararg.out.ll"; then
  echo "FAIL: leaf_vararg should not emit thunk" >&2
  exit 1
fi
echo "PASS: leaf_vararg"

echo "ALL PASS"

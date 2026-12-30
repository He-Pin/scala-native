#!/usr/bin/env sh
# SPDX-License-Identifier: Apache-2.0
#
# Copyright 2026 Scala Native Contributors
#
# The clang of the LLVM releases for Windows loads no pass plugin. There
# helix-standalone runs the passes and clang only generates code. Both ways
# must give the same object file, on every target and at every level.
set -eu

SCRIPT_DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
LLVM_BIN="${LLVM_BIN:-/usr/lib/llvm-16/bin}"
LLVM_MAJOR="${LLVM_MAJOR:-16}"
CLANG="$LLVM_BIN/clang"

if [ ! -x "$CLANG" ]; then
  echo "error: clang not found at $CLANG" >&2
  exit 1
fi

built() {
  sh "$SCRIPT_DIR/build.sh" --target "$1" --llvm-major "$LLVM_MAJOR" | tail -n 1
}
PLUGIN="${1:-$(built statepoint)}"
PROGRAM="${2:-$(built program)}"
for f in "$PLUGIN" "$PROGRAM"; do
  if [ ! -f "$f" ]; then
    echo "error: '$f' not found" >&2
    exit 1
  fi
done

WORK_DIR=$(mktemp -d)
trap 'rm -rf "$WORK_DIR"' EXIT

cat > "$WORK_DIR/module.ll" << 'EOF'
declare ptr addrspace(1) @make(i64)
declare void @use(ptr addrspace(1), i64)
declare void @many(i64, i64, i64, i64, i64, i64, i64, i64, i64, ptr addrspace(1))

define internal i64 @field(ptr addrspace(1) %o) {
  %p = getelementptr i8, ptr addrspace(1) %o, i64 16
  %v = load i64, ptr addrspace(1) %p
  ret i64 %v
}

define ptr addrspace(1) @loop(ptr addrspace(1) %kept, i64 %n) gc "statepoint-example" {
entry:
  br label %head
head:
  %i = phi i64 [ 0, %entry ], [ %next, %body ]
  %last = phi ptr addrspace(1) [ %kept, %entry ], [ %made, %body ]
  %more = icmp slt i64 %i, %n
  br i1 %more, label %body, label %exit
body:
  %f = call i64 @field(ptr addrspace(1) %last)
  %made = call ptr addrspace(1) @make(i64 %f)
  call void @use(ptr addrspace(1) %kept, i64 %i)
  call void @many(i64 1, i64 2, i64 3, i64 4, i64 5, i64 6, i64 7, i64 8, i64 %i, ptr addrspace(1) %made)
  %next = add i64 %i, 1
  br label %head
exit:
  call void @use(ptr addrspace(1) %last, i64 %n)
  ret ptr addrspace(1) %last
}

; A recursion that must stay one, though its result never matters.
define i32 @deeper(i32 %n) noinline optnone {
  %r = call i32 @deeper(i32 %n)
  %s = add i32 %r, 1
  ret i32 %s
}

; Work for the vectorizers, whose choices depend on the target.
define void @scale(ptr noalias %out, ptr noalias %in, i64 %n) {
entry:
  br label %body
body:
  %i = phi i64 [ 0, %entry ], [ %next, %body ]
  %from = getelementptr float, ptr %in, i64 %i
  %x = load float, ptr %from
  %y = fmul float %x, 3.0
  %to = getelementptr float, ptr %out, i64 %i
  store float %y, ptr %to
  %next = add i64 %i, 1
  %done = icmp eq i64 %next, %n
  br i1 %done, label %exit, label %body
exit:
  ret void
}
EOF

for triple in x86_64-pc-linux-gnu x86_64-pc-windows-msvc \
  aarch64-unknown-linux-gnu arm64-apple-macosx13.0.0; do
  for level in -O0 -O1 -O2 -O3 -Os -Oz; do
    options=""
    case "$triple" in x86_64-*) options="-mllvm -no-x86-call-frame-opt" ;; esac
    # Object files for Windows hold the time otherwise.
    fixed=""
    case "$triple" in *-msvc) fixed="-mno-incremental-linker-compatible" ;; esac
    # The program always leaves the stack maps in the format of LLVM.
    GC_HELIX_COMPACT_STACK_MAPS=0 "$CLANG" -w --target="$triple" $options $fixed $level \
      -fpass-plugin="$PLUGIN" -c "$WORK_DIR/module.ll" -o "$WORK_DIR/one.o"
    "$PROGRAM" --target="$triple" $options $level "$WORK_DIR/module.ll" \
      -o "$WORK_DIR/two.bc"
    "$CLANG" -w --target="$triple" $options $fixed $level \
      -Xclang -disable-llvm-passes -c "$WORK_DIR/two.bc" -o "$WORK_DIR/two.o"
    if ! cmp -s "$WORK_DIR/one.o" "$WORK_DIR/two.o"; then
      echo "FAIL: $triple $level: the program and the plugin give other code" >&2
      exit 1
    fi
    if ! grep -aq "llvm_stackmaps\|llvm_st" "$WORK_DIR/two.o"; then
      echo "FAIL: $triple $level: no stack maps" >&2
      exit 1
    fi
  done
  echo "PASS: $triple"
done

if "$PROGRAM" -O9 "$WORK_DIR/module.ll" -o "$WORK_DIR/bad.bc" 2>/dev/null; then
  echo "FAIL: an unknown option was ignored" >&2
  exit 1
fi
echo "PASS: unknown option"

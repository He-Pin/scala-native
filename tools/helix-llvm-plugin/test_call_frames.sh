#!/usr/bin/env sh
# SPDX-License-Identifier: Apache-2.0
#
# Copyright 2026 Scala Native Contributors
#
# The plugin keeps the x86 backend from passing stack arguments with `push`,
# also when the build does not ask for it: slots in a frame are recorded
# relative to a stack pointer that does not move around calls.
set -eu

SCRIPT_DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
LLVM_BIN="${LLVM_BIN:-/usr/lib/llvm-16/bin}"
LLVM_MAJOR="${LLVM_MAJOR:-16}"
CLANG="$LLVM_BIN/clang"

if [ ! -x "$CLANG" ]; then
  echo "error: clang not found at $CLANG" >&2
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

cat > "$WORK_DIR/args.ll" << 'EOF'
target triple = "x86_64-pc-linux-gnu"

declare void @callee(i64, i64, i64, i64, i64, i64, i64, i64, i64)

define void @caller(i64 %a, i64 %b) {
entry:
  call void @callee(i64 %a, i64 %b, i64 %a, i64 %b, i64 %a, i64 %b, i64 1, i64 2, i64 3)
  call void @callee(i64 %b, i64 %a, i64 %b, i64 %a, i64 %b, i64 %a, i64 4, i64 5, i64 6)
  ret void
}
EOF

# Pushes of a constant are arguments, those of a register can be a prologue
count_pushes() {
  "$CLANG" --target=x86_64-pc-linux-gnu -w -O2 -S "$@" \
    "$WORK_DIR/args.ll" -o "$WORK_DIR/args.s"
  grep -c 'push[a-z]*[[:space:]]*\$' "$WORK_DIR/args.s" || true
}

WITHOUT=$(count_pushes)
if [ "$WITHOUT" -eq 0 ]; then
  echo "FAIL: the backend no longer pushes arguments, so this tests nothing" >&2
  exit 1
fi
WITH=$(count_pushes "-fpass-plugin=$PLUGIN")
if [ "$WITH" -ne 0 ]; then
  echo "FAIL: $WITH stack arguments are pushed" >&2
  exit 1
fi
# A build that passes the option as well is fine
WITH=$(count_pushes "-fpass-plugin=$PLUGIN" -mllvm -no-x86-call-frame-opt)
if [ "$WITH" -ne 0 ]; then
  echo "FAIL: $WITH stack arguments are pushed with the option" >&2
  exit 1
fi

echo "PASS: stack arguments are not pushed ($WITHOUT without the plugin)"

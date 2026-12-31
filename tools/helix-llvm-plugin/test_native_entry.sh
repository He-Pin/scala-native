#!/usr/bin/env sh
# SPDX-License-Identifier: Apache-2.0
#
# Copyright 2026 Scala Native Contributors
#
# Functions that native code calls keep the registers of their caller and their
# own references in their frame, see HelixNativeEntry.h.
set -eu

SCRIPT_DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
LLVM_BIN="${LLVM_BIN:-/usr/lib/llvm-16/bin}"
LLVM_MAJOR="${LLVM_MAJOR:-16}"
CLANG="$LLVM_BIN/clang"

PLUGIN="${1:-}"
if [ -z "$PLUGIN" ]; then
  BUILD_OUT=$(sh "$SCRIPT_DIR/build.sh" --target statepoint --llvm-major "$LLVM_MAJOR")
  PLUGIN=$(printf '%s\n' "$BUILD_OUT" | tail -n 1)
fi
if [ ! -x "$CLANG" ] || [ ! -f "$PLUGIN" ]; then
  echo "error: $CLANG or the plugin at $PLUGIN not found" >&2
  exit 1
fi

WORK_DIR=$(mktemp -d)
trap 'rm -rf "$WORK_DIR"' EXIT

cat > "$WORK_DIR/entry.ll" << 'EOF'
declare void @other()
declare ptr addrspace(1) @make()
declare ptr addrspace(1) @again()
declare ptr @raw_make()
declare i32 @personality(...)

define ptr addrspace(1) @managed(ptr addrspace(1) %a) gc "statepoint-example" {
  store volatile i64 0, ptr addrspace(1) %a
  %b = call ptr addrspace(1) @make()
  ret ptr addrspace(1) %b
}

define i64 @leaf(i64 %n) gc "helix-native-entry" {
  %m = add i64 %n, 1
  ret i64 %m
}

define void @plain() gc "helix-native-entry" {
  %a = call ptr addrspace(1) @make()
  %b = call ptr addrspace(1) @managed(ptr addrspace(1) %a)
  ret void
}

define i64 @entry(ptr addrspace(1) %a, i64 %n) gc "helix-native-entry" {
start:
  %b = call ptr addrspace(1) @managed(ptr addrspace(1) %a)
  br label %loop
loop:
  %x = phi ptr addrspace(1) [ %b, %start ], [ %c, %loop ]
  %i = phi i64 [ 0, %start ], [ %j, %loop ]
  %c = call ptr addrspace(1) @make()
  %v = load volatile i64, ptr addrspace(1) %x
  %j = add i64 %i, %v
  %more = icmp slt i64 %j, %n
  br i1 %more, label %loop, label %done
done:
  %w = load volatile i64, ptr addrspace(1) %a
  ret i64 %w
}

define void @decodes(ptr addrspace(1) %a) gc "helix-native-entry" {
  %c = load volatile i32, ptr addrspace(1) %a
  call void @other()
  %b = call ptr addrspace(1) @late_decode(i32 %c)
  store volatile i64 0, ptr addrspace(1) %b
  ret void
}

define internal ptr addrspace(1) @late_decode(i32 %c) noinline memory(none) nounwind willreturn "helix-late-decode" {
  %w = zext i32 %c to i64
  %s = shl i64 %w, 3
  %p = inttoptr i64 %s to ptr addrspace(1)
  ret ptr addrspace(1) %p
}

define i64 @address(ptr %f) gc "helix-native-entry" {
  %a = call ptr addrspace(1) @make()
  %g = getelementptr i64, ptr addrspace(1) %a, i64 1
  %n = ptrtoint ptr addrspace(1) %g to i64
  call void @other()
  %m = xor i64 %n, 5
  ret i64 %m
}

define void @copies(ptr addrspace(1) %a) gc "helix-native-entry" {
  %c = load volatile i32, ptr addrspace(1) %a
  %p = call ptr addrspace(1) @late_decode(i32 %c)
  call void @other()
  %d = call i32 @late_encode(ptr addrspace(1) %p)
  store volatile i32 %d, ptr addrspace(1) %a
  ret void
}

define internal i32 @late_encode(ptr addrspace(1) %p) noinline memory(none) nounwind willreturn "helix-late-encode" {
  %w = ptrtoint ptr addrspace(1) %p to i64
  %s = lshr i64 %w, 3
  %c = trunc i64 %s to i32
  ret i32 %c
}

define i64 @raw(i64 %word) gc "helix-native-entry" {
  %p = call ptr @raw_make()
  call void @other()
  %n = load volatile i64, ptr %p
  %q = inttoptr i64 %word to ptr
  %m = load volatile i64, ptr %q
  %s = add i64 %n, %m
  ret i64 %s
}

define void @pair(ptr %slot, ptr addrspace(1) %a) gc "helix-native-entry" {
  %r = cmpxchg ptr %slot, ptr addrspace(1) null, ptr addrspace(1) %a seq_cst seq_cst
  call void @other()
  %b = extractvalue { ptr addrspace(1), i1 } %r, 0
  store volatile i64 0, ptr addrspace(1) %b
  ret void
}

define void @throws(i1 %c) gc "helix-native-entry" personality ptr @personality {
start:
  br i1 %c, label %first, label %second
first:
  %a = invoke ptr addrspace(1) @make() to label %join unwind label %bad
second:
  %b = invoke ptr addrspace(1) @again() to label %join unwind label %bad
join:
  %x = phi ptr addrspace(1) [ %a, %first ], [ %b, %second ]
  call void @other()
  store volatile i64 0, ptr addrspace(1) %x
  ret void
bad:
  %p = landingpad { ptr, i32 } cleanup
  call void @other()
  resume { ptr, i32 } %p
}
EOF

# What is stored on the stack, the registers named as clobbered, and the calls
"$CLANG" --target=x86_64-unknown-linux-gnu -Wno-override-module -O2 \
  -fpass-plugin="$PLUGIN" -S -emit-llvm "$WORK_DIR/entry.ll" -o "$WORK_DIR/out.ll"
body() { sed -n "/^define .*@$1(/,/^}/p" "$WORK_DIR/out.ll"; }
expect() {
  got=$(body "$1" | grep -c "$3" || true)
  if [ "$got" -ne "$2" ]; then
    body "$1" >&2
    echo "FAIL: @$1 has $got and not $2 times $3" >&2
    exit 1
  fi
}
if grep -q "helix-native-entry" "$WORK_DIR/out.ll"; then
  echo "FAIL: the mark is left" >&2
  exit 1
fi
KEPT="store volatile ptr addrspace(1)"
expect leaf 0 "asm sideeffect"
for f in plain entry throws; do expect $f 1 'asm sideeffect "", "~{rbx}'; done
expect plain 0 "$KEPT"
expect plain 1 "@managed("
# %a, %b and %c, which reach the next round of the loop, and %x
expect entry 4 "$KEPT"
expect throws 3 "$KEPT"
expect decodes 1 "$KEPT"
expect address 1 "$KEPT"
expect copies 2 "$KEPT"
expect raw 1 "store volatile ptr "
expect raw 1 "store volatile i64 "
expect pair 1 "store volatile { ptr addrspace(1), i1 }"

# The registers are saved on every target, and LLVM knows all of their names.
check() {
  target="$1"
  shift
  if ! "$CLANG" --target="$target" -Wno-override-module -O2 -ffreestanding \
      -fpass-plugin="$PLUGIN" -S "$WORK_DIR/$SOURCE.ll" -o "$WORK_DIR/out.s" \
      2> "$WORK_DIR/log" || [ -s "$WORK_DIR/log" ]; then
    head -n 5 "$WORK_DIR/log" >&2
    echo "FAIL: $target" >&2
    exit 1
  fi
  sed -n '/^_*plain:/,/[^a-z_]_*managed/p' "$WORK_DIR/out.s" > "$WORK_DIR/plain.s"
  if ! grep -Eq "(call[lq]?|bl)[[:space:]].*managed" "$WORK_DIR/plain.s"; then
    cat "$WORK_DIR/plain.s" >&2
    echo "FAIL: $target leaves the frame before the call" >&2
    exit 1
  fi
  for register in "$@"; do
    if ! grep -Eq "(push|st[mpdr]|sw|sd).*[^a-z0-9]$register([^0-9]|\$)" \
        "$WORK_DIR/plain.s"; then
      cat "$WORK_DIR/plain.s" >&2
      echo "FAIL: $target does not save $register" >&2
      exit 1
    fi
  done
}
SOURCE=entry
check x86_64-unknown-linux-gnu rbp rbx r12 r13 r14 r15
check x86_64-pc-windows-gnu rbp rbx rsi rdi r12 r13 r14 r15
check aarch64-unknown-linux-gnu x29 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28
check arm64-apple-macosx13.0.0 x29 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28

# Without references in 32-bit code, whose slots HelixSlotRoots.h handles
cat > "$WORK_DIR/small.ll" << 'EOF'
declare void @managed()
define void @plain() gc "helix-native-entry" {
  call void @managed()
  ret void
}
EOF
SOURCE=small
check i686-unknown-linux-gnu ebp ebx esi edi
check riscv32-unknown-linux-gnu s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
check armv7-unknown-linux-gnueabihf r4 r5 r6 r7 r8 r9 r10 r11
check thumbv7-unknown-linux-gnueabihf r4 r5 r6 r7 r8 r9 r10 r11

echo "native entry: OK"

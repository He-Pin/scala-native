#!/usr/bin/env sh
# SPDX-License-Identifier: Apache-2.0
#
# Copyright 2026 Scala Native Contributors
#
# Targets on which LLVM cannot lower statepoints keep references that live
# across a call in stack slots, and the plugin writes the table of the slots
# itself. The test compiles for five 32-bit and two 64-bit targets and decodes
# the tables: every call is listed, and with exactly the slots that the
# code reads again after the call. On 32-bit x86, barriers keep registers.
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

cat > "$WORK_DIR/roots.ll" << 'EOF'
%Huge = type { [2100 x i8] }

declare void @g()
declare ptr addrspace(1) @alloc(i32)
declare void @use(ptr addrspace(1))
declare i32 @pers(...)
declare i32 @fi(ptr addrspace(1), i32)
declare i32 @take(ptr byval(%Huge) align 4)

define i32 @straight(ptr addrspace(1) %a, ptr addrspace(1) %b) gc "statepoint-example" {
  call void @g()
  %x = load i32, ptr addrspace(1) %a
  call void @g()
  %y = load i32, ptr addrspace(1) %b
  %r = add i32 %x, %y
  ret i32 %r
}

define i32 @walk(ptr addrspace(1) %a, ptr addrspace(1) %k) gc "statepoint-example" {
entry:
  br label %l
l:
  %p = phi ptr addrspace(1) [%a, %entry], [%n, %l]
  %s = phi i32 [0, %entry], [%t, %l]
  call void @use(ptr addrspace(1) %p)
  %q = getelementptr i8, ptr addrspace(1) %p, i32 8
  %n = load ptr addrspace(1), ptr addrspace(1) %q
  %x = load i32, ptr addrspace(1) %k
  %t = add i32 %s, %x
  %z = icmp eq ptr addrspace(1) %n, null
  br i1 %z, label %e, label %l
e:
  ret i32 %t
}

define i32 @eh(ptr addrspace(1) %a, ptr addrspace(1) %b) gc "statepoint-example" personality ptr @pers {
entry:
  %r = invoke i32 @fi(ptr addrspace(1) %a, i32 1) to label %ok unwind label %lp
ok:
  %x = load i32, ptr addrspace(1) %a
  %y = add i32 %x, %r
  ret i32 %y
lp:
  %l = landingpad { ptr, i32 } catch ptr null
  call void @g()
  %z = load i32, ptr addrspace(1) %b
  ret i32 %z
}

define ptr addrspace(1) @derived(ptr addrspace(1) %a, i32 %i) gc "statepoint-example" {
  %d = getelementptr i32, ptr addrspace(1) %a, i32 %i
  %o = call ptr addrspace(1) @alloc(i32 8)
  %x = load i32, ptr addrspace(1) %d
  store i32 %x, ptr addrspace(1) %o
  call void @use(ptr addrspace(1) %o)
  %y = load i32, ptr addrspace(1) %d
  store i32 %y, ptr addrspace(1) %o
  ret ptr addrspace(1) %o
}

define i32 @dead(ptr addrspace(1) %a) gc "statepoint-example" {
  %x = load i32, ptr addrspace(1) %a
  call void @g()
  ret i32 %x
}

define i32 @huge(ptr addrspace(1) %a, ptr %s) gc "statepoint-example" {
  %n = call i32 @take(ptr byval(%Huge) align 4 %s)
  %x = load i32, ptr addrspace(1) %a
  %r = add i32 %x, %n
  ret i32 %r
}
EOF

# The record of a call: frame size, padding, number of slots, flags, and for
# each slot the offset, the index of the base, the number of the register, which
# is the stack pointer, and what kind of root it is
cat > "$WORK_DIR/check.py" << 'EOF'
import struct
import sys

triple, path = sys.argv[1], sys.argv[2]
data = open(path, "rb").read()
UNKNOWN = "scanned in full"


def record(at):
    size, _, count, _ = struct.unpack_from("<IIHH", data, at)
    slots = [struct.unpack_from("<iHBB", data, at + 12 + 8 * i) for i in range(count)]
    if size == 0 or any(s[3] >> 1 == 0 for s in slots):
        return UNKNOWN
    offsets = [s[0] for s in slots]
    word = 8 if triple.startswith(("x86_64", "aarch64")) else 4
    for o in offsets:
        assert 0 <= o < size and o % word == 0, (triple, "offset", o, size)
    assert len(set(offsets)) == len(offsets), (triple, "slot listed twice", offsets)
    derived = [s for s in slots if s[3] & 1]
    for s in derived:
        base = slots[s[1]]
        assert not base[3] & 1, (triple, "the base of a slot is derived")
    return (len(slots) - len(derived), len(derived))


functions = []
at, end = 0, len(data)
while at < end:
    (calls,) = struct.unpack_from("<I", data, at)
    places = struct.unpack_from("<%dI" % calls, data, at + 4)
    frames = [at + f for f in struct.unpack_from("<%dI" % calls, data, at + 4 + 4 * calls)]
    end = min([end] + frames)
    assert places[0] == 0 and sorted(set(places)) == list(places), (triple, places)
    functions.append([record(f) for f in frames])
    at += 4 + 8 * calls

# (references, addresses inside objects) per call
expected = [
    [(2, 0), (1, 0)],  # straight: %b alone after the second call
    [(2, 0)],  # walk
    [(2, 0), (1, 0)],  # eh: both ways out of the invoke, then %b
    [(1, 1), (2, 1)],  # derived
    [(0, 0)],  # dead
    # huge: %a, and %s, whose object stays in place while C code uses it. ARM
    # moves the stack pointer around a call with that many arguments, and
    # AArch64 counts from another register, so the frame is scanned in full.
    [(2, 0) if triple.startswith(("i686", "x86_64", "riscv32")) else UNKNOWN],
]
if triple.startswith(("riscv32", "aarch64")):
    expected[-1] *= 2  # memcpy fills in the argument, listed like the call
assert functions == expected, (triple, functions)
EOF

for triple in i686-linux-gnu armv7-linux-gnueabihf armv6-linux-gnueabihf \
  thumbv7em-none-eabi riscv32-unknown-elf x86_64-linux-gnu aarch64-linux-gnu; do
  relax=
  case $triple in
    riscv*)
      # The linker fills in distances in code that it may still relax, and
      # LLVM 16 leaves all distances to it
      if [ "$LLVM_MAJOR" -lt 17 ]; then continue; fi
      relax=-mno-relax
      ;;
  esac
  HELIX_SP_VERIFY=1 HELIX_SP_SLOT_ROOTS=1 "$CLANG" --target=$triple $relax -O2 -w \
    -fpass-plugin="$PLUGIN" -c "$WORK_DIR/roots.ll" -o "$WORK_DIR/roots.o"
  "$LLVM_BIN/llvm-objcopy" --dump-section \
    ".helix_sm_data=$WORK_DIR/roots.bin" "$WORK_DIR/roots.o"
  python3 "$WORK_DIR/check.py" $triple "$WORK_DIR/roots.bin"
  if "$LLVM_BIN/llvm-readobj" -S "$WORK_DIR/roots.o" | grep -q llvm_stackmaps; then
    echo "FAIL: $triple also has a table of LLVM" >&2
    exit 1
  fi
done

# No option is needed where LLVM has no statepoints
"$CLANG" --target=i686-linux-gnu -O2 -w -fpass-plugin="$PLUGIN" -S -emit-llvm \
  "$WORK_DIR/roots.ll" -o "$WORK_DIR/i686.ll"
if grep -q 'gc.statepoint' "$WORK_DIR/i686.ll" ||
  ! grep -q 'llvm.gcroot' "$WORK_DIR/i686.ll"; then
  echo "FAIL: i686 keeps statepoints" >&2
  exit 1
fi
"$CLANG" --target=x86_64-linux-gnu -O2 -w -fpass-plugin="$PLUGIN" -S -emit-llvm \
  "$WORK_DIR/roots.ll" -o "$WORK_DIR/x86_64.ll"
if ! grep -q 'gc.statepoint' "$WORK_DIR/x86_64.ll" ||
  grep -q 'llvm.gcroot' "$WORK_DIR/x86_64.ll"; then
  echo "FAIL: x86_64 no longer uses statepoints" >&2
  exit 1
fi

# Two stack buffers that are never needed at the same time get a slot each: if
# LLVM lets them share one, it lists only one of the two.
case $LLVM_MAJOR in
  16 | 17 | 18 | 19 | 20 | 21) life='i64 24, ' life_type='i64, ' ;;
  *) life='' life_type='' ;;
esac
cat > "$WORK_DIR/buffers.ll" << EOF
%S = type { [6 x ptr] }
declare void @h()
declare void @llvm.lifetime.start.p0(${life_type}ptr)
declare void @llvm.lifetime.end.p0(${life_type}ptr)

define i32 @buffers(ptr addrspace(1) %a, ptr addrspace(1) %b, i32 %i, i32 %j) gc "statepoint-example" {
  %A = alloca %S, align 4
  %B = alloca %S, align 4
  call void @llvm.lifetime.start.p0(${life}ptr %A)
  %A2 = getelementptr i8, ptr %A, i32 8
  %A3 = getelementptr i8, ptr %A, i32 12
  %oa = addrspacecast ptr addrspace(1) %a to ptr
  %ob = addrspacecast ptr addrspace(1) %b to ptr
  store ptr %oa, ptr %A2
  store ptr %ob, ptr %A3
  call void @h()
  %Ai = getelementptr ptr, ptr %A, i32 %i
  %x = load ptr, ptr %Ai
  %xv = load i32, ptr %x
  call void @llvm.lifetime.end.p0(${life}ptr %A)
  call void @llvm.lifetime.start.p0(${life}ptr %B)
  %B2 = getelementptr i8, ptr %B, i32 8
  %B3 = getelementptr i8, ptr %B, i32 12
  store ptr %ob, ptr %B2
  store ptr %oa, ptr %B3
  call void @h()
  %Bi = getelementptr ptr, ptr %B, i32 %j
  %y = load ptr, ptr %Bi
  %yv = load i32, ptr %y
  call void @llvm.lifetime.end.p0(${life}ptr %B)
  %r = add i32 %xv, %yv
  ret i32 %r
}
EOF
# A marker that stands for either of two arrays, one of which is listed
cat > "$WORK_DIR/choice.ll" << EOF
declare void @h(ptr)
declare void @llvm.lifetime.start.p0(${life_type}ptr)
declare void @llvm.lifetime.end.p0(${life_type}ptr)

define i32 @choice(ptr addrspace(1) %a, ptr addrspace(1) %b, i1 %c) gc "statepoint-example" {
  %A = alloca [6 x ptr], align 8
  %B = alloca [200 x i8], align 8
  %C = alloca [200 x i8], align 8
  call void @llvm.lifetime.start.p0(${life}ptr %A)
  %oa = addrspacecast ptr addrspace(1) %a to ptr
  store ptr %oa, ptr %A
  call void @h(ptr %A)
  call void @llvm.lifetime.end.p0(${life}ptr %A)
  %s = select i1 %c, ptr %A, ptr %B
  call void @llvm.lifetime.start.p0(${life}ptr %s)
  store volatile i32 5, ptr %s
  call void @llvm.lifetime.start.p0(${life}ptr %C)
  call void @h(ptr %C)
  call void @llvm.lifetime.end.p0(${life}ptr %C)
  %y = load volatile i32, ptr %s
  call void @llvm.lifetime.end.p0(${life}ptr %s)
  ret i32 %y
}
EOF
# Two calls that ARM could turn into one that runs on both sides of a branch
cat > "$WORK_DIR/sides1.ll" << 'EOF'
declare void @h(ptr, ptr)

define i32 @sides(ptr addrspace(1) %a, ptr addrspace(1) %b, i32 %c) minsize gc "statepoint-example" {
  %z = icmp ne i32 %c, 0
  %q = addrspacecast ptr addrspace(1) %b to ptr
  br i1 %z, label %t, label %e
t:
  call void @h(ptr %q, ptr null)
  br label %j
e:
  %p = addrspacecast ptr addrspace(1) %a to ptr
  %r = addrspacecast ptr addrspace(1) %b to ptr
  call void @h(ptr %p, ptr %r)
  br label %j
j:
  ret i32 3
}
EOF
cat > "$WORK_DIR/sides2.ll" << 'EOF'
declare void @h(ptr)

define i32 @sides(ptr addrspace(1) %a, ptr addrspace(1) %b, i32 %c) gc "statepoint-example" {
  %z = icmp ne i32 %c, 0
  br i1 %z, label %t, label %e
t:
  call void @h(ptr inttoptr (i32 7 to ptr))
  br label %j
e:
  %p = addrspacecast ptr addrspace(1) %a to ptr
  call void @h(ptr %p)
  br label %j
j:
  ret i32 3
}
EOF
cat > "$WORK_DIR/sides3.ll" << 'EOF'
declare void @h(ptr, ptr)

define i32 @sides(ptr addrspace(1) %a, ptr addrspace(1) %b, i32 %c) gc "statepoint-example" {
  %z = icmp ne i32 %c, 0
  br i1 %z, label %t, label %e
t:
  %q = addrspacecast ptr addrspace(1) %b to ptr
  call void @h(ptr %q, ptr null)
  br label %j
e:
  %p = addrspacecast ptr addrspace(1) %a to ptr
  %r = addrspacecast ptr addrspace(1) %b to ptr
  call void @h(ptr %p, ptr %r)
  br label %j
j:
  %x = load i32, ptr addrspace(1) %a
  ret i32 %x
}
EOF
# The return address is not last in the frame if a library call saves it
cat > "$WORK_DIR/saves.ll" << 'EOF'
declare void @h(ptr)

define i32 @saves(ptr addrspace(1) %a, ptr addrspace(1) %b) gc "statepoint-example" {
  %p = addrspacecast ptr addrspace(1) %a to ptr
  call void @h(ptr %p)
  %x = load i32, ptr addrspace(1) %a
  %y = load i32, ptr addrspace(1) %b
  %r = add i32 %x, %y
  ret i32 %r
}
EOF
# Every byte of the array takes a word of the stack, which is more than a short
# instruction can skip
cat > "$WORK_DIR/bytes.ll" << 'EOF'
declare void @h(ptr addrspace(1), [131 x i8])

define i32 @bytes(ptr addrspace(1) %a, ptr addrspace(1) %b, [131 x i8] %v) gc "statepoint-example" {
  call void @h(ptr addrspace(1) %b, [131 x i8] %v)
  %x = load i32, ptr addrspace(1) %a
  call void @h(ptr addrspace(1) %a, [131 x i8] %v)
  %y = load i32, ptr addrspace(1) %b
  %r = add i32 %x, %y
  ret i32 %r
}
EOF
cat > "$WORK_DIR/check2.py" << 'EOF'
import struct
import sys

data = open(sys.argv[1], "rb").read()
kind, given = sys.argv[2], int(sys.argv[3])
(calls,) = struct.unpack_from("<I", data, 0)
assert calls == given, (kind, "calls", calls, given)
seen = []
for at in struct.unpack_from("<%dI" % calls, data, 4 + 4 * calls):
    size, _, count, _ = struct.unpack_from("<IIHH", data, at)
    slots = [struct.unpack_from("<iHBB", data, at + 12 + 8 * i) for i in range(count)]
    exact = size and all(s[3] >> 1 for s in slots)
    listed = kind != "bytes" and not (kind == "saves" and len(sys.argv) > 4)
    assert exact == listed, (kind, "scanned", size, slots)
    if exact:
        assert all(0 <= s[0] < size and s[0] % 4 == 0 for s in slots), (kind, size, slots)
    seen.append({s[0] for s in slots})
if kind == "buffers":
    # The words at 8 and 12 of each, next to each other
    for words in seen:
        assert any(o + 4 in words for o in words), (kind, seen)
    assert len(seen[0] | seen[1]) >= 4, (kind, "share a slot", seen)
EOF
check() { # TRIPLE KIND [OPTION]: a table entry for each call that is left in LLVM IR
  set -- "$1" "$2" "--target=$1 -O2 -w -fpass-plugin=$PLUGIN ${3-}" "${3-}"
  # shellcheck disable=SC2086
  given=$(HELIX_SP_VERIFY=1 "$CLANG" $3 -S -emit-llvm "$WORK_DIR/$2.ll" -o - |
    grep -c 'call void @h(')
  # shellcheck disable=SC2086
  "$CLANG" $3 -c "$WORK_DIR/$2.ll" -o "$WORK_DIR/$2.o"
  "$LLVM_BIN/llvm-objcopy" --dump-section \
    ".helix_sm_data=$WORK_DIR/$2.bin" "$WORK_DIR/$2.o"
  python3 "$WORK_DIR/check2.py" "$WORK_DIR/$2.bin" "$2" "$given" ${4:+"$4"}
}
for triple in i686-linux-gnu armv7-linux-gnueabihf thumbv7em-none-eabi; do
  for kind in buffers sides1 sides2 sides3; do check $triple $kind; done
done
check thumbv6m-none-eabi bytes
check riscv32-linux-gnu saves
check riscv32-linux-gnu saves -msave-restore

# No marker is left where one of them could mean another array
if [ "$LLVM_MAJOR" -lt 22 ]; then
  "$CLANG" --target=i686-linux-gnu -O2 -w -fpass-plugin="$PLUGIN" -S \
    -emit-llvm "$WORK_DIR/choice.ll" -o "$WORK_DIR/choice.out.ll"
  if grep -q 'call void @llvm.lifetime' "$WORK_DIR/choice.out.ll"; then
    echo "FAIL: a lifetime marker of a choice between arrays is left" >&2
    exit 1
  fi
fi

# 32-bit x86 calls the barriers through functions that keep the registers, and
# uses them after
cat > "$WORK_DIR/keep.ll" << 'EOF'
declare void @h()
declare ptr addrspace(1) @scalanative_GC_helix_load_barrier(ptr addrspace(1), ptr)
declare void @scalanative_GC_helix_satb_barrier(ptr)
define i32 @load(ptr addrspace(1) %ref, ptr %slot, i32 %a, i32 %b) gc "statepoint-example" {
  %x = load volatile i32, ptr %slot
  %r = call ptr addrspace(1) @scalanative_GC_helix_load_barrier(ptr addrspace(1) %ref, ptr %slot) "gc-leaf-function"
  %v = load i32, ptr addrspace(1) %r
  %s = add i32 %v, %x
  store i32 %s, ptr %slot
  call void @h()
  ret i32 %s
}
define double @store(ptr %slot, double %d, i32 %a) gc "statepoint-example" {
  %x = load volatile i32, ptr %slot
  %e = fmul double %d, %d
  call void @scalanative_GC_helix_satb_barrier(ptr %slot) "gc-leaf-function"
  store i32 %x, ptr %slot
  call void @h()
  ret double %e
}
define ptr addrspace(1) @other(ptr addrspace(1) %ref) {
  %r = call ptr addrspace(1) @scalanative_GC_helix_load_barrier(ptr addrspace(1) %ref, ptr null)
  ret ptr addrspace(1) %r
}
EOF
"$CLANG" --target=i686-linux-gnu -msse2 -O2 -w -fpass-plugin="$PLUGIN" \
  -c "$WORK_DIR/keep.ll" -o "$WORK_DIR/keep.o"
"$LLVM_BIN/llvm-objdump" -dr "$WORK_DIR/keep.o" > "$WORK_DIR/keep.s"
[ "$(grep -c 'call.*<.*load_barrier_keep>' "$WORK_DIR/keep.s")" -eq 1 ]
[ "$(grep -c 'call.*<.*satb_barrier_keep>' "$WORK_DIR/keep.s")" -eq 1 ]
if sed -n '/call.*_keep>/,/call/p' "$WORK_DIR/keep.s" | grep '%esp'; then
  echo "FAIL: a register was saved around a barrier" >&2
  exit 1
fi
# The way back for objects that stay touches no vector register
if sed -n '/<.*load_barrier_keep>:/,/ret/p' "$WORK_DIR/keep.s" |
  grep '%xmm'; then
  echo "FAIL: vectors were saved for an object that stays" >&2
  exit 1
fi
"$LLVM_BIN/llvm-objdump" -d "$WORK_DIR/keep.o" |
  sed -n '/<.*load_barrier_moving>:/,/ret/p' > "$WORK_DIR/keep.s"
[ "$(grep -c 'xmm7' "$WORK_DIR/keep.s")" -eq 2 ]
# There are no vectors to save, or LLVM would clear their upper halves
for case in mno-sse:1 mavx:0 mavx512bw:0; do
  "$CLANG" --target=i686-linux-gnu "-${case%:*}" -O2 -w \
    -fpass-plugin="$PLUGIN" -c "$WORK_DIR/keep.ll" -o "$WORK_DIR/keep.o"
  "$LLVM_BIN/llvm-objdump" -d "$WORK_DIR/keep.o" |
    sed -n '/<.*load_barrier_moving>:/,/ret/p' > "$WORK_DIR/keep.s"
  if [ "$(grep -c '>:' "$WORK_DIR/keep.s")" -ne "${case#*:}" ] ||
    grep 'mm[0-7]' "$WORK_DIR/keep.s"; then
    echo "FAIL: wrong saves with -${case%:*}" >&2
    exit 1
  fi
done

# The same in a program, with barriers that change all registers they may
cat > "$WORK_DIR/run.ll" << 'EOF'
declare void @h()
declare ptr addrspace(1) @scalanative_GC_helix_load_barrier(ptr addrspace(1), ptr)
declare void @scalanative_GC_helix_satb_barrier(ptr)
define i32 @load(ptr addrspace(1) %ref, ptr %slot, ptr %in, ptr %out) gc "statepoint-example" {
  call void @h()
  %a = load volatile i32, ptr %in
  %p = getelementptr <4 x float>, ptr %in, i32 1
  %x = load volatile <4 x float>, ptr %p
  %q = getelementptr <4 x float>, ptr %in, i32 2
  %y = load volatile <4 x float>, ptr %q
  %r = call ptr addrspace(1) @scalanative_GC_helix_load_barrier(ptr addrspace(1) %ref, ptr %slot) "gc-leaf-function"
  store volatile i32 %a, ptr %out
  %p2 = getelementptr <4 x float>, ptr %out, i32 1
  store volatile <4 x float> %x, ptr %p2
  %q2 = getelementptr <4 x float>, ptr %out, i32 2
  store volatile <4 x float> %y, ptr %q2
  %s = load volatile i32, ptr %slot
  %n = ptrtoint ptr addrspace(1) %r to i32
  %t = sub i32 %n, %s
  ret i32 %t
}
define i32 @store(ptr %slot, ptr %in, ptr %out) gc "statepoint-example" {
  call void @h()
  %a = load volatile i32, ptr %in
  %p = getelementptr <4 x float>, ptr %in, i32 1
  %x = load volatile <4 x float>, ptr %p
  call void @scalanative_GC_helix_satb_barrier(ptr %slot) "gc-leaf-function"
  store volatile i32 %a, ptr %out
  %p2 = getelementptr <4 x float>, ptr %out, i32 1
  store volatile <4 x float> %x, ptr %p2
  %s = load volatile i32, ptr %slot
  ret i32 %s
}
EOF
cat > "$WORK_DIR/run.c" << 'EOF'
typedef unsigned Vector __attribute__((vector_size(16)));
struct State {
    unsigned char evac, marking, weak, shift;
    unsigned base, size, unused[2];
    unsigned char *moving;
};
static unsigned char moving[4] = {0, 1, 0, 0};
struct State scalanative_GC_helix_state = {1, 1, 0, 20, 0x10000000,
                                           0x400000, {0, 0}, moving};
static unsigned calls, slotSeen;
static void clobber(void) {
    __asm__ volatile("movl $-1, %%eax\n movl %%eax, %%ecx\n movl %%eax, %%edx"
                     ::: "eax", "ecx", "edx");
#ifdef __SSE2__
    __asm__ volatile(
        "pcmpeqd %%xmm0, %%xmm0\n movdqa %%xmm0, %%xmm1\n"
        "movdqa %%xmm0, %%xmm2\n movdqa %%xmm0, %%xmm3\n"
        "movdqa %%xmm0, %%xmm4\n movdqa %%xmm0, %%xmm5\n"
        "movdqa %%xmm0, %%xmm6\n movdqa %%xmm0, %%xmm7"
        ::: "xmm0", "xmm1", "xmm2", "xmm3", "xmm4", "xmm5", "xmm6", "xmm7");
#endif
}
unsigned scalanative_GC_helix_load_barrier(unsigned ref, void *slot) {
    calls++;
    slotSeen = (unsigned)slot;
    clobber();
    return ref + 0x100000;
}
void scalanative_GC_helix_satb_barrier(void *slot) {
    calls++;
    slotSeen = (unsigned)slot;
    clobber();
}
void h(void) {}
int load(unsigned ref, void *slot, const Vector *in, Vector *out);
int store(void *slot, const Vector *in, Vector *out);
static int differ(const Vector *a, const Vector *b, int count) {
    const unsigned *x = (const unsigned *)a, *y = (const unsigned *)b;
    int result = x[0] != y[0];
    for (int i = 4; i < count * 4; i++) result |= x[i] != y[i];
    return result;
}
static int run(void) {
    static const Vector in[3] = {{7}, {1, 2, 3, 4}, {5, 6, 8, 9}};
    static Vector out[3];
    static unsigned slot = 40;
    // Outside of the heap, at its end, stays, moves
    static const unsigned refs[4] = {0x1000, 0x10400000, 0x10000008,
                                     0x10100008};
    for (int i = 0; i < 4; i++) {
        unsigned expected = refs[i] + (i == 3 ? 0x100000 : 0) - 40;
        out[0][0] = out[1][0] = out[2][0] = 0;
        if (load(refs[i], &slot, in, out) != (int)expected) return 1;
        if (calls != (i == 3) || differ(in, out, 3)) return 2;
    }
    if (slotSeen != (unsigned)&slot) return 3;
    out[0][0] = out[1][0] = slotSeen = 0;
    if (store(&slot, in, out) != 40 || calls != 2) return 4;
    return slotSeen != (unsigned)&slot || differ(in, out, 2) ? 5 : 0;
}
__attribute__((force_align_arg_pointer)) void _start(void) {
    int status = run();
    __asm__ volatile("int $0x80" :: "a"(1), "b"(status));
    __builtin_unreachable();
}
EOF
if [ "$(uname -s)-$(uname -m)" = Linux-x86_64 ]; then
  for flags in "-msse2 -fno-pic" "-msse2 -fPIC" "-mno-sse -fno-pic"; do
    # shellcheck disable=SC2086
    "$CLANG" --target=i686-linux-gnu $flags -O2 -w -fpass-plugin="$PLUGIN" \
      -c "$WORK_DIR/run.ll" -o "$WORK_DIR/run.o"
    # shellcheck disable=SC2086
    "$CLANG" --target=i686-linux-gnu $flags -fno-pic -O1 -w -ffreestanding \
      -c "$WORK_DIR/run.c" -o "$WORK_DIR/run-c.o"
    if ! "$CLANG" --target=i686-linux-gnu -nostdlib -static -no-pie \
      "$WORK_DIR/run.o" "$WORK_DIR/run-c.o" -o "$WORK_DIR/run" \
      2> /dev/null; then
      echo "SKIP: cannot link 32-bit programs"
      break
    fi
    "$WORK_DIR/run" && status=0 || status=$?
    if [ "$status" -eq 126 ]; then
      echo "SKIP: cannot run 32-bit programs"
      break
    elif [ "$status" -ne 0 ]; then
      echo "FAIL: barriers with $flags lose a value, code $status" >&2
      exit 1
    fi
  done
fi

"$CLANG" --target=armv7-linux-gnueabihf -O2 -w -fpass-plugin="$PLUGIN" \
  -c "$WORK_DIR/keep.ll" -o "$WORK_DIR/keep.o"
if "$LLVM_BIN/llvm-nm" "$WORK_DIR/keep.o" | grep '_keep$'; then
  echo "FAIL: there is no such barrier on ARM" >&2
  exit 1
fi

echo "PASS: the tables list the slots of every call on all targets"

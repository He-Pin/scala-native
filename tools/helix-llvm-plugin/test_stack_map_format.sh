#!/usr/bin/env sh
# SPDX-License-Identifier: Apache-2.0
#
# Copyright 2026 Scala Native Contributors
#
# Modules with the flag `helix-stack-maps` get their stack maps in the format of
# HelixStackMapPrinter.h. Links the same functions with it and with the format
# of LLVM, and checks that both describe the same calls.
set -eu

SCRIPT_DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
LLVM_BIN="${LLVM_BIN:-/usr/lib/llvm-16/bin}"
LLVM_MAJOR="${LLVM_MAJOR:-16}"
CLANG="$LLVM_BIN/clang"
LLD="$LLVM_BIN/ld.lld"
READOBJ="$LLVM_BIN/llvm-readobj"
NM="$LLVM_BIN/llvm-nm"

for tool in "$CLANG" "$LLD" "$READOBJ" "$NM"; do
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

WORK_DIR=$(mktemp -d)
trap 'rm -rf "$WORK_DIR"' EXIT

cat > "$WORK_DIR/body.ll" << 'EOF'
$shared = comdat any

declare void @first()
declare void @second(ptr addrspace(1))
declare void @fill(ptr)

define ptr addrspace(1) @roots(ptr addrspace(1) %a, ptr addrspace(1) %b) gc "statepoint-example" {
  call void @first()
  call void @second(ptr addrspace(1) %a)
  %n = load volatile i64, ptr addrspace(1) %a
  call void @second(ptr addrspace(1) %b)
  %odd = and i64 %n, 1
  %c = icmp eq i64 %odd, 0
  %r = select i1 %c, ptr addrspace(1) %a, ptr addrspace(1) %b
  ret ptr addrspace(1) %r
}

; The same frame again, and an address inside of an object.
define i64 @inside(ptr addrspace(1) %a, i64 %i) section "other" gc "statepoint-example" {
entry:
  %at = getelementptr i64, ptr addrspace(1) %a, i64 %i
  br label %loop
loop:
  %n = phi i64 [ 0, %entry ], [ %m, %loop ]
  call void @first()
  %x = load volatile i64, ptr addrspace(1) %at
  %m = add i64 %n, %x
  %c = icmp slt i64 %m, 100
  br i1 %c, label %loop, label %done
done:
  ret i64 %m
}

; A raw stack slot.
define linkonce_odr i64 @shared(ptr addrspace(1) %a) comdat gc "statepoint-example" {
  %slot = alloca { i64, ptr, [2 x ptr] }, align 8
  call void @fill(ptr %slot)
  call void @second(ptr addrspace(1) %a)
  %p = getelementptr { i64, ptr, [2 x ptr] }, ptr %slot, i64 0, i32 1
  %v = load i64, ptr %p
  %w = load volatile i64, ptr addrspace(1) %a
  %s = add i64 %v, %w
  ret i64 %s
}

; A frame without a fixed size.
define void @grows(ptr addrspace(1) %a, i64 %n) gc "statepoint-example" {
  %mem = alloca i8, i64 %n
  call void @fill(ptr %mem)
  call void @second(ptr addrspace(1) %a)
  store volatile i64 0, ptr addrspace(1) %a
  ret void
}

; Two addresses with a base of their own, beside a raw slot.
define i64 @several(ptr addrspace(1) %a, ptr addrspace(1) %b, i64 %i) gc "statepoint-example" {
entry:
  %slot = alloca ptr, align 8
  %in_a = getelementptr i64, ptr addrspace(1) %a, i64 %i
  %in_b = getelementptr i64, ptr addrspace(1) %b, i64 %i
  br label %loop
loop:
  %n = phi i64 [ 0, %entry ], [ %m, %loop ]
  call void @fill(ptr %slot)
  call void @second(ptr addrspace(1) %b)
  %x = load volatile i64, ptr addrspace(1) %in_a
  %y = load volatile i64, ptr addrspace(1) %in_b
  %z = add i64 %x, %y
  %m = add i64 %n, %z
  %c = icmp slt i64 %m, 100
  br i1 %c, label %loop, label %done
done:
  %v = load i64, ptr %slot
  %w = load volatile i64, ptr addrspace(1) %a
  %s = add i64 %v, %w
  %t = add i64 %s, %m
  ret i64 %t
}

define void @no_calls() gc "statepoint-example" {
  ret void
}

define void @start() {
  %r = call ptr addrspace(1) @roots(ptr addrspace(1) null, ptr addrspace(1) null)
  %s = call i64 @shared(ptr addrspace(1) null)
  ret void
}
EOF
cat > "$WORK_DIR/flag.ll" << 'EOF'

!llvm.module.flags = !{!0}
!0 = !{i32 7, !"helix-stack-maps", i32 1}
EOF

cat > "$WORK_DIR/check.py" << 'EOF'
import struct, sys


class Elf:
    def __init__(self, path):
        self.data = open(path, 'rb').read()
        shoff, = struct.unpack_from('<Q', self.data, 40)
        shentsize, shnum, shstrndx = struct.unpack_from('<HHH', self.data, 58)
        raw = [struct.unpack_from('<IIQQQQ', self.data, shoff + i * shentsize)
               for i in range(shnum)]
        names = raw[shstrndx][4]
        self.sections = {}
        for name, _, _, addr, off, size in raw:
            end = self.data.index(b'\0', names + name)
            key = self.data[names + name:end].decode()
            self.sections[key] = (addr, off, size)

    def at(self, addr, fmt):
        for a, off, size in self.sections.values():
            if a and a <= addr < a + size:
                return struct.unpack_from('<' + fmt, self.data, off + addr - a)
        sys.exit(f'nothing at {addr:#x}')


def ofLlvm(elf):
    """Return address: (frame size, places)."""
    if '.llvm_stackmaps' not in elf.sections:
        sys.exit('no .llvm_stackmaps')
    _, pos, _ = elf.sections['.llvm_stackmaps']
    data = elf.data
    nfuncs, nconsts, _ = struct.unpack_from('<III', data, pos + 4)
    pos += 16
    funcs = [struct.unpack_from('<QQQ', data, pos + 24 * i)
             for i in range(nfuncs)]
    pos += 24 * nfuncs + 8 * nconsts
    calls = {}
    for addr, stack, records in funcs:
        for _ in range(records):
            offset, _, nlocs = struct.unpack_from('<IHH', data, pos + 8)
            locs = [struct.unpack_from('<BBHHHi', data, pos + 16 + 12 * i)
                    for i in range(nlocs)]
            pos = (pos + 16 + 12 * nlocs + 7) & ~7
            nouts, = struct.unpack_from('<H', data, pos + 2)
            pos = (pos + 4 + 4 * nouts + 7) & ~7
            size = stack if stack < 1 << 32 else 0
            calls[addr + offset] = (size, roots(locs))
    return calls


def roots(locs):
    """A list of [type, register, offset, derived, index of the base]."""
    deopt = 3 + locs[2][5]
    out = []
    for i in range(3, deopt, 3):
        slot, first, count = locs[i:i + 3]
        out += [[3, slot[3], slot[5] + first[5] + 8 * w, 1, None]
                for w in range(count[5])]
    raw, base = len(out), None
    for i, l in enumerate(locs[deopt:]):
        derived = i & 1
        if not derived:
            base = None
        if l[0] not in (1, 3):
            continue
        place = [l[0], l[3], l[5] if l[0] == 3 else 0]
        known = [k for k in range(raw, len(out)) if out[k][:3] == place]
        at = known[0] if known else len(out)
        if not known:
            out.append(place + [derived, base if derived else None])
        elif not derived or at == base:
            out[at][3:] = [0, None]
        elif out[at][3] and out[at][4] is None:
            out[at][4] = base
        if not derived:
            base = at
    return out


def ofPlugin(elf):
    if '.llvm_stackmaps' in elf.sections:
        sys.exit('both formats')
    start, _, size = elf.sections['helix_sm_index']
    calls, frames, derived, starts = {}, set(), 0, []
    for at in range(start, start + size, 8):
        first, distance = elf.at(at, 'ii')
        data = at + 4 + distance
        count, = elf.at(data, 'I')
        offsets = elf.at(data + 4, f'{count}I')
        frame = elf.at(data + 4 + 4 * count, f'{count}I')
        if list(offsets) != sorted(set(offsets)):
            sys.exit(f'offsets out of order: {offsets}')
        starts.append(at + first)
        for o, f in zip(offsets, frame):
            stack, zero, nlocs, flags = elf.at(data + f, 'IIHH')
            locs = [elf.at(data + f + 12 + 8 * i, 'iHBB')
                    for i in range(nlocs)]
            usesFp = any(l[2] == 6 and l[3] >> 1 == 3 for l in locs)
            x86 = struct.unpack_from('<H', elf.data, 18)[0] == 62
            if zero != 0 or flags != (6 if usesFp and x86 else 2):
                sys.exit(f'header {zero} {flags}')
            for l in locs:
                derived += l[1] != 0xffff
            frames.add(data + f)
            places = [[l[3] >> 1, l[2], l[0], l[3] & 1,
                       None if l[1] == 0xffff else l[1]] for l in locs]
            calls[at + first + o - offsets[0]] = (stack, places)
    if starts != sorted(starts):
        sys.exit('functions out of order')
    return calls, len(frames), derived


def fromFirst(calls):
    # The code comes behind the stack maps, which differ in size.
    return {a - min(calls): calls[a] for a in sorted(calls)}


expected = fromFirst(ofLlvm(Elf(sys.argv[1])))
got, frames, derived = ofPlugin(Elf(sys.argv[2]))
got = fromFirst(got)
if len(expected) < 8 or got != expected:
    sys.exit(f'{expected}\n{got}')
if frames >= len(got):
    sys.exit(f'{frames} frames for {len(got)} calls')
if derived == 0:
    sys.exit('no derived pointer')
if not any(sum(p[3] and p[4] is None for p in c[1]) >= 3 for c in got.values()):
    sys.exit('the raw slot is missing')
# What the linker removes takes its entries along.
kept, _, _ = ofPlugin(Elf(sys.argv[3]))
if not 0 < len(kept) < len(got):
    sys.exit(f'{len(kept)} of {len(got)} calls left')
print('OK')
EOF

# compile <out> <target> <files with the module>
compile() {
  out="$1"
  target="$2"
  shift 2
  { echo "target triple = \"$target\""; cat "$@"; } > "$out.ll"
  "$CLANG" --target="$target" -Wno-override-module -O2 -ffunction-sections \
    -fno-pic -fpass-plugin="$PLUGIN" -c "$out.ll" -o "$out.o"
}

for arch in x86_64 aarch64; do
  target="$arch-unknown-linux-gnu"
  for format in llvm plugin; do
    out="$WORK_DIR/$arch-$format"
    if [ "$format" = llvm ]; then
      compile "$out" "$target" "$WORK_DIR/body.ll"
    elif ! compile "$out" "$target" "$WORK_DIR/body.ll" "$WORK_DIR/flag.ll" \
        2> "$out.log"; then
      cat "$out.log" >&2
      exit 1
    fi
    "$LLD" -static -e start --unresolved-symbols=ignore-all "$out.o" -o "$out.exe"
  done
  "$LLD" -static -e start --unresolved-symbols=ignore-all --gc-sections \
    -u __start_helix_sm_index "$WORK_DIR/$arch-plugin.o" -o "$WORK_DIR/$arch-gc.exe"
  python3 "$WORK_DIR/check.py" "$WORK_DIR/$arch-llvm.exe" \
    "$WORK_DIR/$arch-plugin.exe" "$WORK_DIR/$arch-gc.exe"
done

# The runtime reads each frame on its own, so that no reference may stay in a
# register, where only a walk over all callees would find it.
out="$WORK_DIR/registers"
cat "$WORK_DIR/body.ll" "$WORK_DIR/flag.ll" > "$out.ll"
if "$CLANG" --target=x86_64-unknown-linux-gnu -Wno-override-module -O2 \
    -fpass-plugin="$PLUGIN" -mllvm -max-registers-for-gc-values=8 \
    -mllvm -fixup-allow-gcptr-in-csr -c "$out.ll" -o "$out.o" \
    2> "$out.log" ||
    ! grep -q "a reference in a register" "$out.log"; then
  echo "FAIL: a reference in a register was accepted" >&2
  exit 1
fi

# With LTO the linker generates the code. The plugin is loaded for the link
# alone, as before LLVM 20 it must not see the modules earlier.
for lto in thin full; do
  for format in llvm plugin; do
    out="$WORK_DIR/lto-$format"
    flag="$WORK_DIR/flag.ll"
    if [ "$format" = llvm ]; then flag=/dev/null; fi
    { echo 'target triple = "x86_64-unknown-linux-gnu"'
      cat "$WORK_DIR/body.ll" "$flag"; } > "$out.ll"
    "$CLANG" -Wno-override-module -O2 -fno-pic -ffunction-sections \
      -flto=$lto -c "$out.ll" -o "$out.o"
    "$LLD" -static -e start --unresolved-symbols=ignore-all \
      --load-pass-plugin="$PLUGIN" --lto-O2 "$out.o" -o "$out.exe" \
      -u roots -u inside -u several -u grows
  done
  python3 "$WORK_DIR/check.py" "$WORK_DIR/lto-llvm.exe" \
    "$WORK_DIR/lto-plugin.exe" "$WORK_DIR/x86_64-gc.exe"
done

# What the runtime finds, with both formats: a line for every return address. The
# second object has functions of its own, and one that the first one has as well.
RUNTIME="$SCRIPT_DIR/../../nativelib/src/main/resources/scala-native"
if [ "$(uname -sm)" = "Linux x86_64" ]; then
  cat > "$WORK_DIR/reader.c" << 'EOF'
#include "HelixStackMap.c"
#include <stdio.h>

void thread_yield(void) {}
void first(void) {}
void second(void *p) { (void)p; }
void fill(void *p) { (void)p; }
extern const uint8_t __executable_start[], etext[];

int main(void) {
    HelixStackMap map;
    uint8_t *raw;
    uintptr_t slide;
    if (!HelixStackMap_LoadFromSelfElf(&map, &raw, &slide)) return 1;
    fprintf(stderr, "%s\n", map.functions != NULL ? "in place" : "decoded");
    for (const uint8_t *p = __executable_start; p < etext; p++) {
        const uintptr_t ret = (uintptr_t)p;
        const HelixStackMapEntry *e = HelixStackMap_FindRecord(&map, ret);
        if (e == NULL) continue;
        printf("size %u fp %d:", e->stackSize,
               HelixStackMap_HasFpAtTop(&map, e, ret));
        for (int i = 0; i < e->numLocations; i++) {
            const HelixStackMapLocation *l =
                &HelixStackMap_Locations(&map, e)[i];
            printf(" %d(%d%+d)%s%d", l->locType, l->dwarfRegNum, l->offset,
                   l->isDerived ? "<-" : "", (int16_t)l->baseLocIndex);
        }
        printf("\n");
    }
    return 0;
}
EOF
  sed -E 's/@(roots|inside|several|grows|no_calls|start)/@more_\1/' \
    "$WORK_DIR/body.ll" > "$WORK_DIR/more.ll"
  "$CLANG" -O1 -w -D_GNU_SOURCE -DSCALANATIVE_GC_HELIX -DHELIX_FOOTPRINT_DISABLED=1 -DSCALANATIVE_HELIX_STATEPOINT \
    -I"$RUNTIME" -I"$RUNTIME/gc" -I"$RUNTIME/gc/helix" -fno-pic \
    -c "$WORK_DIR/reader.c" -o "$WORK_DIR/reader.o"
  target="x86_64-unknown-linux-gnu"
  for format in llvm plugin; do
    run="$WORK_DIR/run-$format"
    flag="$WORK_DIR/flag.ll"
    if [ "$format" = llvm ]; then flag=/dev/null; fi
    compile "$run-1" "$target" "$WORK_DIR/body.ll" "$flag"
    compile "$run-2" "$target" "$WORK_DIR/more.ll" "$flag"
    "$CLANG" -no-pie "$WORK_DIR/reader.o" "$run-1.o" "$run-2.o" -o "$run"
    "$run" > "$run.txt" 2> "$run.kind"
  done
  if [ "$(cat "$WORK_DIR/run-llvm.kind")" != decoded ] ||
      [ "$(cat "$WORK_DIR/run-plugin.kind")" != "in place" ]; then
    echo "FAIL: the runtime read another format" >&2
    exit 1
  fi
  diff "$WORK_DIR/run-llvm.txt" "$WORK_DIR/run-plugin.txt"
  lines=$(wc -l < "$WORK_DIR/run-plugin.txt")
  if [ "$lines" -lt 24 ] || ! grep -q "<-1" "$WORK_DIR/run-plugin.txt"; then
    echo "FAIL: $lines calls found" >&2
    exit 1
  fi
fi

# Other object formats keep the one of LLVM.
for target in x86_64-apple-macosx13.0.0 x86_64-pc-windows-gnu; do
  out="$WORK_DIR/other"
  sed 's/section "other" //; s/^\$shared.*//; s/ comdat gc/ gc/' \
    "$WORK_DIR/body.ll" > "$WORK_DIR/plain.ll"
  compile "$out" "$target" "$WORK_DIR/plain.ll" "$WORK_DIR/flag.ll"
  "$READOBJ" --sections "$out.o" > "$out.sections"
  if ! grep -q "llvm_stackmaps" "$out.sections" ||
      grep -q "helix_sm" "$out.sections"; then
    echo "FAIL: stack maps for $target" >&2
    exit 1
  fi
done

# Nothing in a Mach-O file refers to the table, so `-dead_strip` needs a mark to
# keep it. A module with no table does not name it.
cat > "$WORK_DIR/leaf.ll" << 'EOF'
define ptr addrspace(1) @leaf(ptr addrspace(1) %a) gc "statepoint-example" {
  ret ptr addrspace(1) %a
}
EOF
for target in arm64-apple-macosx13.0.0 x86_64-apple-macosx13.0.0; do
  out="$WORK_DIR/macho"
  compile "$out" "$target" "$WORK_DIR/plain.ll" "$WORK_DIR/flag.ll"
  "$NM" -m "$out.o" > "$out.symbols"
  if ! grep -q "no dead strip.*__LLVM_StackMaps" "$out.symbols"; then
    echo "FAIL: the linker may drop the stack maps for $target" >&2
    exit 1
  fi
  compile "$out" "$target" "$WORK_DIR/leaf.ll" "$WORK_DIR/flag.ll"
  if "$NM" -m "$out.o" | grep -q "__LLVM_StackMaps"; then
    echo "FAIL: stack maps without a call for $target" >&2
    exit 1
  fi
done

echo "stack map format: OK"

#!/usr/bin/env sh
# SPDX-License-Identifier: Apache-2.0
#
# Copyright 2026 Scala Native Contributors
#
# Numbers computed from the address of an object, such as the card of a slot:
# the collector does not update them, so none may be used past a safepoint. The
# plugin computes them again from the reference, or pins the object. `check.py`
# looks for uses past a safepoint on its own: it has to find them in the modules
# as written and after the optimizer alone, and none after the plugin.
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

cat > "$WORK_DIR/bits.in" << 'EOF'
target triple = "x86_64-pc-linux-gnu"

@heap = external global i64
@cards = external global ptr
declare void @poll()
declare void @use(i64)
declare void @leaf(i64) "gc-leaf-function"
declare i32 @personality(...)
declare i64 @llvm.usub.sat.i64(i64, i64)

; stale 1: the card is computed ahead of the loop.
define void @hoisted(ptr addrspace(1) %obj, ptr addrspace(1) %val, i32 %n) gc "statepoint-example" {
entry:
  %slot = getelementptr i8, ptr addrspace(1) %obj, i64 24
  %raw = addrspacecast ptr addrspace(1) %slot to ptr
  %bits = ptrtoint ptr %raw to i64
  %base = load i64, ptr @heap
  %off = sub i64 %bits, %base
  %index = lshr i64 %off, 9
  %table = load ptr, ptr @cards
  %card = getelementptr i8, ptr %table, i64 %index
  br label %loop
loop:
  %i = phi i32 [ 0, %entry ], [ %i.next, %loop ]
  store ptr addrspace(1) %val, ptr addrspace(1) %slot
  store atomic i8 1, ptr %card monotonic, align 1
  call void @poll()
  %i.next = add i32 %i, 1
  %more = icmp slt i32 %i.next, %n
  br i1 %more, label %loop, label %exit
exit:
  ret void
}

; stale 1: the poll is taken now and then, in a block of its own.
define void @cold_poll(ptr addrspace(1) %obj, ptr addrspace(1) %val, ptr %flag) gc "statepoint-example" {
entry:
  %bits = ptrtoint ptr addrspace(1) %obj to i64
  %index = lshr i64 %bits, 9
  %table = load ptr, ptr @cards
  br label %loop
loop:
  store ptr addrspace(1) %val, ptr addrspace(1) %obj
  %card = getelementptr i8, ptr %table, i64 %index
  store atomic i8 1, ptr %card monotonic, align 1
  %f = load volatile i32, ptr %flag
  %stop = icmp eq i32 %f, 1
  br i1 %stop, label %exit, label %next
next:
  %asked = icmp eq i32 %f, 2
  br i1 %asked, label %slow, label %loop
slow:
  call void @poll()
  br label %loop
exit:
  ret void
}

; stale 0: a loop without a safepoint keeps what was computed ahead of it.
define void @no_poll(ptr addrspace(1) %obj, i32 %n) gc "statepoint-example" {
entry:
  call void @poll()
  %bits = ptrtoint ptr addrspace(1) %obj to i64
  %index = lshr i64 %bits, 9
  br label %loop
loop:
  %i = phi i32 [ 0, %entry ], [ %i.next, %loop ]
  %x = zext i32 %i to i64
  %sum = add i64 %index, %x
  call void @leaf(i64 %sum)
  %i.next = add i32 %i, 1
  %more = icmp slt i32 %i.next, %n
  br i1 %more, label %loop, label %exit
exit:
  call void @poll()
  ret void
}

; stale 1: the argument of the first call is read ahead of it.
define void @one_block(ptr addrspace(1) %obj) gc "statepoint-example" {
entry:
  %bits = ptrtoint ptr addrspace(1) %obj to i64
  %next = add i64 %bits, 8
  call void @use(i64 %next)
  call void @use(i64 %next)
  ret void
}

; stale 1: an address of the inner loop that comes back past the poll of the
; outer one.
define void @nested(ptr addrspace(1) %obj, i32 %n, i32 %m) gc "statepoint-example" {
entry:
  %bits = ptrtoint ptr addrspace(1) %obj to i64
  br label %outer
outer:
  %i = phi i32 [ 0, %entry ], [ %i.next, %latch ]
  br label %inner
inner:
  %j = phi i32 [ 0, %outer ], [ %j.next, %inner ]
  call void @leaf(i64 %bits)
  %j.next = add i32 %j, 1
  %again = icmp slt i32 %j.next, %m
  br i1 %again, label %inner, label %latch
latch:
  call void @poll()
  %i.next = add i32 %i, 1
  %more = icmp slt i32 %i.next, %n
  br i1 %more, label %outer, label %exit
exit:
  ret void
}

; stale 0: the loop computes the address again after the poll.
define void @fresh_each_time(ptr addrspace(1) %obj, i32 %n) gc "statepoint-example" {
entry:
  br label %loop
loop:
  %i = phi i32 [ 0, %entry ], [ %i.next, %loop ]
  %bits = ptrtoint ptr addrspace(1) %obj to i64
  call void @leaf(i64 %bits)
  call void @poll()
  %i.next = add i32 %i, 1
  %more = icmp slt i32 %i.next, %n
  br i1 %more, label %loop, label %exit
exit:
  ret void
}

; stale 1: merged past the poll.
define i64 @merged(ptr addrspace(1) %a, ptr addrspace(1) %b, i1 %c) gc "statepoint-example" {
entry:
  %bits.a = ptrtoint ptr addrspace(1) %a to i64
  br i1 %c, label %left, label %right
left:
  call void @poll()
  br label %join
right:
  %bits.b = ptrtoint ptr addrspace(1) %b to i64
  br label %join
join:
  %bits = phi i64 [ %bits.a, %left ], [ %bits.b, %right ]
  ret i64 %bits
}

; stale 1: read on the edge out of a call that ends its block.
define i64 @edge(ptr addrspace(1) %a, i1 %c) gc "statepoint-example" personality ptr @personality {
entry:
  %bits = ptrtoint ptr addrspace(1) %a to i64
  br i1 %c, label %calls, label %join
calls:
  invoke void @poll() to label %join unwind label %lpad
join:
  %r = phi i64 [ 0, %entry ], [ %bits, %calls ]
  %s = phi i64 [ 1, %entry ], [ %bits, %calls ]
  %t = add i64 %r, %s
  ret i64 %t
lpad:
  %e = landingpad token cleanup
  ret i64 0
}

; stale 1: each path computes its own card, the mark is past the poll.
define void @merged_card(ptr addrspace(1) %a, ptr addrspace(1) %b, i1 %c) gc "statepoint-example" {
entry:
  br i1 %c, label %left, label %right
left:
  %raw.a = addrspacecast ptr addrspace(1) %a to ptr
  %slot.a = getelementptr i8, ptr %raw.a, i64 24
  %bits.a = ptrtoint ptr %slot.a to i64
  %base.a = load i64, ptr @heap
  %off.a = sub i64 %bits.a, %base.a
  %index.a = lshr i64 %off.a, 9
  br label %join
right:
  %bits.b = ptrtoint ptr addrspace(1) %b to i64
  %base.b = load i64, ptr @heap
  %off.b = sub i64 %bits.b, %base.b
  %index.b = lshr i64 %off.b, 9
  br label %join
join:
  %index = phi i64 [ %index.a, %left ], [ %index.b, %right ]
  %table = load ptr, ptr @cards
  %card = getelementptr i8, ptr %table, i64 %index
  call void @poll()
  store atomic i8 1, ptr %card monotonic, align 1
  ret void
}

; stale 1: one path has no object, and what is merged is merged again.
define i64 @merged_twice(ptr addrspace(1) %a, ptr addrspace(1) %b, i1 %c, i1 %d) gc "statepoint-example" {
entry:
  br i1 %c, label %some, label %first
some:
  %bits.a = ptrtoint ptr addrspace(1) %a to i64
  %ref.a = lshr i64 %bits.a, 3
  br label %first
first:
  %one = phi i64 [ 0, %entry ], [ %ref.a, %some ]
  br i1 %d, label %other, label %second
other:
  %bits.b = ptrtoint ptr addrspace(1) %b to i64
  %ref.b = lshr i64 %bits.b, 3
  br label %second
second:
  %two = phi i64 [ %one, %first ], [ %ref.b, %other ]
  %more = add i64 %two, 1
  call void @poll()
  ret i64 %more
}

; stale 0: merged and used ahead of the poll, so it stays merged.
define void @merged_fresh(ptr addrspace(1) %a, ptr addrspace(1) %b, i1 %c) gc "statepoint-example" {
entry:
  br i1 %c, label %left, label %right
left:
  %bits.a = ptrtoint ptr addrspace(1) %a to i64
  br label %join
right:
  %bits.b = ptrtoint ptr addrspace(1) %b to i64
  br label %join
join:
  %bits = phi i64 [ %bits.a, %left ], [ %bits.b, %right ]
  call void @leaf(i64 %bits)
  call void @poll()
  ret void
}

; stale 1: a switch enters the block on several edges from one block.
define i64 @merged_edges(ptr addrspace(1) %a, ptr addrspace(1) %b, i32 %n) gc "statepoint-example" {
entry:
  %bits.a = ptrtoint ptr addrspace(1) %a to i64
  switch i32 %n, label %right [
    i32 0, label %join
    i32 1, label %join
  ]
right:
  %bits.b = ptrtoint ptr addrspace(1) %b to i64
  br label %join
join:
  %bits = phi i64 [ %bits.a, %entry ], [ %bits.a, %entry ], [ %bits.b, %right ]
  call void @poll()
  ret i64 %bits
}

; stale 1: the loop goes on with another object now and then, and so does the
; card.
define void @merged_loop(ptr addrspace(1) %a, ptr addrspace(1) %b, ptr %flag) gc "statepoint-example" {
entry:
  %bits.a = ptrtoint ptr addrspace(1) %a to i64
  %index.a = lshr i64 %bits.a, 9
  br label %loop
loop:
  %index = phi i64 [ %index.a, %entry ], [ %next, %latch ]
  call void @leaf(i64 %index)
  %f = load volatile i32, ptr %flag
  switch i32 %f, label %latch [
    i32 1, label %change
    i32 2, label %exit
  ]
change:
  %bits.b = ptrtoint ptr addrspace(1) %b to i64
  %index.b = lshr i64 %bits.b, 9
  br label %latch
latch:
  %next = phi i64 [ %index, %loop ], [ %index.b, %change ]
  call void @poll()
  br label %loop
exit:
  ret void
}

; stale 1: the handler sees the object after the call.
define i64 @unwound(ptr addrspace(1) %a) gc "statepoint-example" personality ptr @personality {
entry:
  %bits = ptrtoint ptr addrspace(1) %a to i64
  invoke void @poll() to label %done unwind label %pad
done:
  ret i64 0
pad:
  %late = phi i64 [ %bits, %entry ]
  %lp = landingpad { ptr, i32 }
          cleanup
  ret i64 %late
}

; stale 1: plain pointers are merged and selected before their bits are read.
define i64 @merged_pointers(ptr addrspace(1) %a, ptr addrspace(1) %b, i1 %c, i1 %d) gc "statepoint-example" {
entry:
  br i1 %c, label %left, label %right
left:
  %raw.a = addrspacecast ptr addrspace(1) %a to ptr
  %slot.a = getelementptr i8, ptr %raw.a, i64 24
  br label %join
right:
  %raw.b = addrspacecast ptr addrspace(1) %b to ptr
  %slot.b = getelementptr i8, ptr %raw.b, i64 16
  br label %join
join:
  %slot = phi ptr [ %slot.a, %left ], [ %slot.b, %right ]
  %raw.c = addrspacecast ptr addrspace(1) %a to ptr
  %one = select i1 %d, ptr %slot, ptr %raw.c
  %bits = ptrtoint ptr %one to i64
  call void @poll()
  ret i64 %bits
}

; stale 1: four references encoded at once.
define void @vector(ptr addrspace(1) %a, ptr addrspace(1) %b, ptr addrspace(1) %c, ptr addrspace(1) %d, ptr %out, i32 %n) gc "statepoint-example" {
entry:
  %v0 = insertelement <4 x ptr addrspace(1)> poison, ptr addrspace(1) %a, i64 0
  %v1 = insertelement <4 x ptr addrspace(1)> %v0, ptr addrspace(1) %b, i64 1
  %v2 = insertelement <4 x ptr addrspace(1)> %v1, ptr addrspace(1) %c, i64 2
  %v3 = insertelement <4 x ptr addrspace(1)> %v2, ptr addrspace(1) %d, i64 3
  %bits = ptrtoint <4 x ptr addrspace(1)> %v3 to <4 x i64>
  %shifted = lshr <4 x i64> %bits, <i64 3, i64 3, i64 3, i64 3>
  %encoded = trunc <4 x i64> %shifted to <4 x i32>
  br label %loop
loop:
  %i = phi i32 [ 0, %entry ], [ %i.next, %loop ]
  store <4 x i32> %encoded, ptr %out
  call void @poll()
  %i.next = add i32 %i, 1
  %more = icmp slt i32 %i.next, %n
  br i1 %more, label %loop, label %exit
exit:
  ret void
}

; stale 1: a landing pad cannot hold the merge of its own edge.
define i64 @merged_into_pad(ptr addrspace(1) %a, ptr addrspace(1) %b, i1 %c) gc "statepoint-example" personality ptr @personality {
entry:
  %x = ptrtoint ptr addrspace(1) %a to i64
  br i1 %c, label %left, label %join
left:
  %y = ptrtoint ptr addrspace(1) %b to i64
  br label %join
join:
  %m = phi i64 [ %x, %entry ], [ %y, %left ]
  invoke void @poll() to label %done unwind label %pad
done:
  %once = phi i64 [ %m, %join ]
  ret i64 %once
pad:
  %late = phi i64 [ %m, %join ]
  %lp = landingpad token cleanup
  ret i64 %late
}

; stale 1: the card number is a part of the bits.
define void @masked_card(ptr addrspace(1) %a) gc "statepoint-example" {
entry:
  %bits = ptrtoint ptr addrspace(1) %a to i64
  %shifted = lshr i64 %bits, 9
  %index = and i64 %shifted, 67108863
  call void @leaf(i64 %index)
  call void @poll()
  call void @leaf(i64 %index)
  ret void
}

; stale 1: a function of the compiler.
define i64 @intrinsics(ptr addrspace(1) %a) gc "statepoint-example" {
entry:
  %bits = ptrtoint ptr addrspace(1) %a to i64
  %base = load i64, ptr @heap
  %off = call i64 @llvm.usub.sat.i64(i64 %bits, i64 %base)
  %index = lshr i64 %off, 9
  call void @poll()
  ret i64 %index
}

; stale 1: each step reads the one before it twice, a copy has as many steps.
define i64 @shared_steps(ptr addrspace(1) %a, i1 %c) gc "statepoint-example" {
entry:
  %x0 = ptrtoint ptr addrspace(1) %a to i64
STEPS
  call void @poll()
  ret i64 %x24
}

; stale 1: the number of elements ahead of an aligned address. Both loops have
; to agree on it, so it is not computed again.
define i32 @kept_count(ptr addrspace(1) %a, i32 %n) gc "statepoint-example" {
entry:
  %bits = ptrtoint ptr addrspace(1) %a to i64
  %back = sub i64 0, %bits
  %bytes = and i64 %back, 7
  %ahead = trunc i64 %bytes to i32
  br label %first
first:
  %i = phi i32 [ 0, %entry ], [ %i.next, %first ]
  call void @poll()
  %i.next = add i32 %i, 1
  %more = icmp slt i32 %i.next, %ahead
  br i1 %more, label %first, label %second
second:
  %j = phi i32 [ %ahead, %first ], [ %j.next, %second ]
  call void @poll()
  %j.next = add i32 %j, 8
  %again = icmp slt i32 %j.next, %n
  br i1 %again, label %second, label %exit
exit:
  ret i32 %j.next
}

; stale 1: a hash.
define i64 @kept_hash(ptr addrspace(1) %a) gc "statepoint-example" {
entry:
  %bits = ptrtoint ptr addrspace(1) %a to i64
  %high = lshr i64 %bits, 32
  %mixed = xor i64 %bits, %high
  %hash = mul i64 %mixed, 2654435769
  call void @poll()
  call void @use(i64 %hash)
  ret i64 %hash
}

; stale 1: a distance.
define i64 @kept_distance(ptr addrspace(1) %a, ptr addrspace(1) %b) gc "statepoint-example" {
entry:
  %from = ptrtoint ptr addrspace(1) %a to i64
  %to = ptrtoint ptr addrspace(1) %b to i64
  %bytes = sub i64 %to, %from
  call void @poll()
  call void @use(i64 %bytes)
  ret i64 %bytes
}

; stale 1: the address follows the object, how far into it is counted once.
define i64 @kept_offset(ptr addrspace(1) %a) gc "statepoint-example" {
entry:
  %raw = addrspacecast ptr addrspace(1) %a to ptr
  %bits = ptrtoint ptr %raw to i64
  %back = sub i64 0, %bits
  %ahead = and i64 %back, 7
  %slot = getelementptr i8, ptr %raw, i64 %ahead
  %address = ptrtoint ptr %slot to i64
  call void @poll()
  call void @use(i64 %address)
  ret i64 %ahead
}

; stale 0: where the object is does not change what the comparison said.
define i64 @compared(ptr addrspace(1) %a) gc "statepoint-example" {
entry:
  %bits = ptrtoint ptr addrspace(1) %a to i64
  %base = load i64, ptr @heap
  %inside = icmp uge i64 %bits, %base
  call void @poll()
  %r = zext i1 %inside to i64
  ret i64 %r
}

; stale 0: not a reference.
define i64 @not_managed(ptr %a) gc "statepoint-example" {
entry:
  %bits = ptrtoint ptr %a to i64
  call void @poll()
  ret i64 %bits
}

; As compiled: the store and its barrier are in the loop, it is the optimizer
; that computes the card ahead of it.
; optimized 1
define void @as_compiled(ptr addrspace(1) %obj, ptr addrspace(1) %val, i32 %n) gc "statepoint-example" {
entry:
  br label %loop
loop:
  %i = phi i32 [ 0, %entry ], [ %i.next, %loop ]
  %slot = getelementptr i8, ptr addrspace(1) %obj, i64 24
  %raw = addrspacecast ptr addrspace(1) %slot to ptr
  store atomic ptr addrspace(1) %val, ptr %raw seq_cst, align 8
  %bits = ptrtoint ptr %raw to i64
  %base = load i64, ptr @heap, !invariant.load !0
  %off = sub i64 %bits, %base
  %index = lshr i64 %off, 9
  %table = load ptr, ptr @cards
  %card = getelementptr i8, ptr %table, i64 %index
  store atomic i8 1, ptr %card monotonic, align 1
  call void @poll()
  %i.next = add i32 %i, 1
  %more = icmp slt i32 %i.next, %n
  br i1 %more, label %loop, label %exit
exit:
  ret void
}

!0 = !{}
EOF
steps=$(awk 'BEGIN {
  for (i = 1; i <= 24; i++) {
    printf "  %%s%d = add i64 %%x%d, %d\n", i, i - 1, i
    printf "  %%x%d = select i1 %%c, i64 %%x%d, i64 %%s%d\n", i, i - 1, i
  }
}')
awk -v steps="$steps" '{ if ($0 == "STEPS") print steps; else print }' \
  "$WORK_DIR/bits.in" > "$WORK_DIR/bits.ll"

cat > "$WORK_DIR/check.py" << 'EOF'
import re
import sys

# Functions in which a number computed from the address of a reference is used
# past a safepoint: `check.py <module> none`, or `<module> written|optimized` to
# compare with the comments in the module. In those called kept_* one always is.
text = open(sys.argv[1]).read()
mode = sys.argv[2]

NAME = r'%[-\w.$]+'


def parse(body):
    blocks, order, cur = {}, [], None
    for line in body.splitlines():
        line = line.split(' ;')[0].rstrip()
        m = re.match(r'^([-\w.$]+):', line)
        if m:
            cur = m.group(1)
            blocks[cur] = []
            order.append(cur)
        elif line.strip() and not line.strip().startswith(';'):
            if cur is None:
                cur = 'entry'
                blocks[cur] = []
                order.append(cur)
            if blocks[cur] and blocks[cur][-1].rstrip().endswith(('to label', ',')):
                blocks[cur][-1] += ' ' + line.strip()
            elif re.match(r'^\s+to label', line) or re.match(r'^\s+cleanup', line):
                blocks[cur][-1] += ' ' + line.strip()
            else:
                blocks[cur].append(line.strip())
    return blocks, order


def is_safepoint(ins):
    return bool(re.search(r'\b(call|invoke)\b.*@(poll|use)\(', ins)
                or 'gc.statepoint' in ins)


def stale(args, body):
    blocks, order = parse(body)
    managed = set(re.findall(r'addrspace\(1\)[^,)]*?(' + NAME + ')', args))
    raw, bits, home = set(), set(), {}
    MEMORY = (r'(icmp|fcmp|load|store|cmpxchg|atomicrmw|invoke|landingpad|'
              r'(tail )?call (?!\S+( \S+)* @llvm\.usub))')
    changed = True
    while changed:
        changed = False
        for b in order:
            for k, ins in enumerate(blocks[b]):
                m = re.match('(' + NAME + r') = (.*)', ins)
                if not m:
                    continue
                name, rhs = m.groups()
                ops = set(re.findall(NAME, rhs))
                home[name] = (b, k)
                size = len(managed) + len(raw) + len(bits)
                if ('gc.relocate' in rhs or
                        re.match(r'getelementptr .*?ptr addrspace\(1\)', rhs)):
                    managed.add(name)
                elif re.match(r'(phi|select i1 \S+) ptr addrspace\(1\)', rhs):
                    managed.add(name)
                elif rhs.startswith('addrspacecast ptr addrspace(1)'):
                    raw.add(name)
                elif re.match(r'getelementptr|phi ptr|select i1 \S+ ptr', rhs) and ops & raw:
                    raw.add(name)
                elif re.match(r'(insertelement|shufflevector) .*addrspace\(1\)', rhs) and ops & (managed | bits):
                    bits.add(name)
                elif rhs.startswith('ptrtoint') and ops & (raw | managed):
                    bits.add(name)
                elif ops & bits and not re.match(MEMORY, rhs):
                    bits.add(name)
                if size != len(managed) + len(raw) + len(bits):
                    changed = True

    def successors(b):
        return re.findall(r'label %([-\w.$]+)', blocks[b][-1]) if blocks[b] else []

    # Walks from each definition, `past` once a safepoint was seen.
    for name in bits:
        b, k = home[name]
        seen, work = set(), [(b, k + 1, False, None)]
        while work:
            b, k, past, frm = work.pop()
            again = False
            for i in range(k, len(blocks[b])):
                ins = blocks[b][i]
                if home[name] == (b, i):
                    again = True
                    break
                rhs = ins.split(' = ', 1)[-1]
                if rhs.startswith('phi'):
                    for v, p in re.findall(r'\[ ([^,]+), %([-\w.$]+) \]', rhs):
                        if past and v == name and p == frm:
                            return True
                elif past and name in re.findall(NAME, re.sub(r'label ' + NAME, '', rhs)):
                    return True
                if is_safepoint(ins):
                    past = True
            if again:
                continue
            for s in successors(b):
                if (s, past, b) not in seen:
                    seen.add((s, past, b))
                    work.append((s, 0, past, b))
    return False


bad = 0
count = 0
for m in re.finditer(r'((?:^;[^\n]*\n)*)^define [^@]*@(\w+)\(([^\n]*)\{\n(.*?)^\}',
                     text, re.M | re.S):
    comment, fn, args, body = m.groups()
    got = stale(args, body)
    count += 1
    if mode == 'none':
        want = fn.startswith('kept_')
    elif mode == 'written':
        want = '; stale 1' in comment
    else:
        want = got if fn != 'as_compiled' else True
    if got != want:
        print('FAIL: %s: past a safepoint: %s, expected %s' % (fn, got, want))
        bad = 1
if count != 27:
    print('FAIL: %d functions' % count)
    bad = 1
sys.exit(bad)
EOF

python3 "$WORK_DIR/check.py" "$WORK_DIR/bits.ll" written

"$OPT" -passes='default<O2>' -S "$WORK_DIR/bits.ll" -o "$WORK_DIR/plain.ll"
python3 "$WORK_DIR/check.py" "$WORK_DIR/plain.ll" optimized

for level in O0 O2; do
  HELIX_SP_PLUGIN_STATS=1 "$OPT" -load-pass-plugin="$PLUGIN" -passes="default<$level>" -S \
    "$WORK_DIR/bits.ll" -o "$WORK_DIR/$level.ll" 2> "$WORK_DIR/$level.log"
  if ! grep -q 'address_bits_merged=0' "$WORK_DIR/$level.log"; then
    echo "FAIL: $level: a merged number was left as it is" >&2
    exit 1
  fi
  "$OPT" -passes=verify -disable-output "$WORK_DIR/$level.ll"
  python3 "$WORK_DIR/check.py" "$WORK_DIR/$level.ll" none
done

# Where a number cannot be computed again, its object has to stay in place: the
# safepoint gets an address in it that marks it as pinned.
python3 - > "$WORK_DIR/pinned.ll" << 'EOF'
print("""target triple = "x86_64-pc-linux-gnu"

declare void @poll()
declare void @fill(ptr)
declare void @leaf(i64) "gc-leaf-function"
declare void @leaf_pointer(ptr) "gc-leaf-function"
declare void @leaf_vector(<2 x i64>) "gc-leaf-function"
declare i1 @more() "gc-leaf-function"
declare i64 @llvm.umin.i64(i64, i64)

; The number of bytes left is the same wherever the object is, though the
; address it was counted from is merged.
define void @distance(ptr addrspace(1) %a) gc "statepoint-example" {
entry:
  %end = getelementptr i8, ptr addrspace(1) %a, i64 4096
  %z = ptrtoint ptr addrspace(1) %end to i64
  %start = ptrtoint ptr addrspace(1) %a to i64
  br label %skip
skip:
  %at = phi i64 [ %start, %entry ], [ %next, %skip ]
  %next = add i64 %at, 8
  %again = call i1 @more()
  br i1 %again, label %skip, label %counted
counted:
  %left = sub i64 %z, %at
  br label %loop
loop:
  %i = phi i64 [ 0, %counted ], [ %i.next, %loop ]
  call void @leaf(i64 %i)
  call void @poll()
  %i.next = add i64 %i, 8
  %in = icmp ult i64 %i.next, %left
  br i1 %in, label %loop, label %exit
exit:
  ret void
}

; The same, as the optimizer may write it.
define void @distance_not(ptr addrspace(1) %a) gc "statepoint-example" {
entry:
  %end = getelementptr i8, ptr addrspace(1) %a, i64 4096
  %z = ptrtoint ptr addrspace(1) %end to i64
  %start = ptrtoint ptr addrspace(1) %a to i64
  br label %skip
skip:
  %at = phi i64 [ %start, %entry ], [ %next, %skip ]
  %next = add i64 %at, 8
  %again = call i1 @more()
  br i1 %again, label %skip, label %counted
counted:
  %not = xor i64 %at, -1
  %left = add i64 %z, %not
  br label %loop
loop:
  %i = phi i64 [ 0, %counted ], [ %i.next, %loop ]
  call void @leaf(i64 %i)
  call void @poll()
  %i.next = add i64 %i, 8
  %in = icmp ult i64 %i.next, %left
  br i1 %in, label %loop, label %exit
exit:
  ret void
}

; It goes down from the end of the object, which may be where the next region
; starts.
define void @from_end(ptr addrspace(1) %a, i64 %n) gc "statepoint-example" {
entry:
  %end = getelementptr i8, ptr addrspace(1) %a, i64 %n
  %start = ptrtoint ptr addrspace(1) %end to i64
  br label %loop
loop:
  %at = phi i64 [ %start, %entry ], [ %next, %loop ]
  %i = phi i64 [ 0, %entry ], [ %i.next, %loop ]
  %next = add i64 %at, -8
  call void @leaf(i64 %next)
  call void @poll()
  %i.next = add i64 %i, 1
  %more = icmp ne i64 %i.next, 10
  br i1 %more, label %loop, label %exit
exit:
  ret void
}

; Which one is smaller may change when the objects move.
define void @smaller(ptr addrspace(1) %a, ptr addrspace(1) %b) gc "statepoint-example" {
  %x = ptrtoint ptr addrspace(1) %a to i64
  %y = ptrtoint ptr addrspace(1) %b to i64
  %least = call i64 @llvm.umin.i64(i64 %x, i64 %y)
  call void @poll()
  call void @leaf(i64 %least)
  ret void
}

; Two numbers at once, each with its own object.
define void @two_cursors(ptr addrspace(1) %a, ptr addrspace(1) %b, i64 %n) gc "statepoint-example" {
entry:
  %x = ptrtoint ptr addrspace(1) %a to i64
  %y = ptrtoint ptr addrspace(1) %b to i64
  %one = insertelement <2 x i64> poison, i64 %x, i32 0
  %two = insertelement <2 x i64> %one, i64 %y, i32 1
  br label %loop
loop:
  %at = phi <2 x i64> [ %two, %entry ], [ %next, %loop ]
  %i = phi i64 [ 0, %entry ], [ %i.next, %loop ]
  call void @leaf_vector(<2 x i64> %at)
  call void @poll()
  %next = add <2 x i64> %at, <i64 8, i64 8>
  %i.next = add i64 %i, 1
  %more = icmp ne i64 %i.next, %n
  br i1 %more, label %loop, label %exit
exit:
  ret void
}

; Which object it is is chosen for each number.
define void @two_choices(ptr addrspace(1) %a, ptr addrspace(1) %b, <2 x i1> %c, i64 %n) gc "statepoint-example" {
entry:
  %x = ptrtoint ptr addrspace(1) %a to i64
  %y = ptrtoint ptr addrspace(1) %b to i64
  %one = insertelement <2 x i64> poison, i64 %x, i32 0
  %other = insertelement <2 x i64> poison, i64 %y, i32 0
  %all.one = shufflevector <2 x i64> %one, <2 x i64> poison, <2 x i32> zeroinitializer
  %all.other = shufflevector <2 x i64> %other, <2 x i64> poison, <2 x i32> zeroinitializer
  %two = select <2 x i1> %c, <2 x i64> %all.one, <2 x i64> %all.other
  br label %loop
loop:
  %at = phi <2 x i64> [ %two, %entry ], [ %next, %loop ]
  %i = phi i64 [ 0, %entry ], [ %i.next, %loop ]
  call void @leaf_vector(<2 x i64> %at)
  call void @poll()
  %next = add <2 x i64> %at, <i64 8, i64 8>
  %i.next = add i64 %i, 1
  %more = icmp ne i64 %i.next, %n
  br i1 %more, label %loop, label %exit
exit:
  ret void
}

; The number advances around the loop, and is compared with one that does not.
define void @cursor(ptr addrspace(1) %a, i64 %n) gc "statepoint-example" {
entry:
  %start = ptrtoint ptr addrspace(1) %a to i64
  %end = add i64 %start, %n
  br label %loop
loop:
  %at = phi i64 [ %start, %entry ], [ %next, %loop ]
  call void @leaf(i64 %at)
  call void @poll()
  %next = add i64 %at, 8
  %more = icmp ne i64 %next, %end
  br i1 %more, label %loop, label %exit
exit:
  ret void
}

; Several edges of a switch bring the same pointer.
define void @same_block_twice(ptr addrspace(1) %a, i32 %n) gc "statepoint-example" {
entry:
  %raw = addrspacecast ptr addrspace(1) %a to ptr
  %slot = getelementptr i8, ptr %raw, i64 16
  call void @poll()
  switch i32 %n, label %other [ i32 1, label %join
                                i32 2, label %join ]
other:
  br label %join
join:
  %p = phi ptr [ %slot, %entry ], [ %slot, %entry ], [ null, %other ]
  call void @leaf_pointer(ptr %p)
  ret void
}

; The sum of two addresses is none, but it is again once one is taken away.
define void @sum(ptr addrspace(1) %a, ptr addrspace(1) %b) gc "statepoint-example" {
  %x = ptrtoint ptr addrspace(1) %a to i64
  %y = ptrtoint ptr addrspace(1) %b to i64
  %sum = add i64 %x, %y
  %one = sub i64 %sum, %y
  call void @poll()
  call void @leaf(i64 %one)
  ret void
}

; So is twice an address.
define void @twice(ptr addrspace(1) %a) gc "statepoint-example" {
  %x = ptrtoint ptr addrspace(1) %a to i64
  %both = shl i64 %x, 1
  call void @poll()
  call void @leaf(i64 %both)
  ret void
}

; Two numbers in one.
define void @lanes(ptr addrspace(1) %a, ptr addrspace(1) %b) gc "statepoint-example" {
  %x = ptrtoint ptr addrspace(1) %a to i64
  %y = ptrtoint ptr addrspace(1) %b to i64
  %one = insertelement <2 x i64> poison, i64 %x, i32 0
  %two = insertelement <2 x i64> %one, i64 %y, i32 1
  %parts = bitcast <2 x i64> %two to <4 x i32>
  %again = bitcast <4 x i32> %parts to <2 x i64>
  call void @poll()
  call void @leaf_vector(<2 x i64> %again)
  ret void
}

; The call may move objects while it works on the one that it gets.
define void @passed(ptr addrspace(1) %a, ptr addrspace(1) %b, i1 %c) gc "statepoint-example" {
entry:
  %x = ptrtoint ptr addrspace(1) %a to i64
  br i1 %c, label %other, label %join
other:
  %y = ptrtoint ptr addrspace(1) %b to i64
  br label %join
join:
  %at = phi i64 [ %x, %entry ], [ %y, %other ]
  %p = inttoptr i64 %at to ptr
  call void @fill(ptr %p)
  ret void
}

; The pointer may be to an object, or to somewhere that is not known.
define void @passed_either(ptr addrspace(1) %a, ptr %other, i1 %c) gc "statepoint-example" {
  %raw = addrspacecast ptr addrspace(1) %a to ptr
  %slot = getelementptr i8, ptr %raw, i64 16
  %p = select i1 %c, ptr %slot, ptr %other
  call void @fill(ptr %p)
  ret void
}

; Each choice depends on the one before it.
define void @choices(ptr addrspace(1) %a, ptr addrspace(1) %b, ptr %flag) gc "statepoint-example" {
entry:
  %r0 = getelementptr i8, ptr addrspace(1) %a, i64 8
  %s0 = getelementptr i8, ptr addrspace(1) %b, i64 8""")
for i in range(40):
    print(f"""  %c{i} = load volatile i1, ptr %flag
  %r{i + 1} = select i1 %c{i}, ptr addrspace(1) %r{i}, ptr addrspace(1) %s{i}
  %s{i + 1} = select i1 %c{i}, ptr addrspace(1) %s{i}, ptr addrspace(1) %r{i}""")
print("""  %start = ptrtoint ptr addrspace(1) %r40 to i64
  br label %loop
loop:
  %at = phi i64 [ %start, %entry ], [ %next, %loop ]
  %next = add i64 %at, 8
  call void @leaf(i64 %next)
  call void @poll()
  %again = call i1 @more()
  br i1 %again, label %loop, label %exit
exit:
  ret void
}

; Each merge depends on the one before it.
define void @chained(ptr addrspace(1) %a, ptr %flag) gc "statepoint-example" {
entry:
  %n0 = ptrtoint ptr addrspace(1) %a to i64
  br label %join0""")
for i in range(16):
    if i:
        print(f"join{i}:\n  %n{i} = phi i64 [ %n{i - 1}, %join{i - 1} ],"
              f" [ %s{i - 1}, %step{i - 1} ]")
    else:
        print("join0:")
    print(f"""  %c{i} = load volatile i1, ptr %flag
  br i1 %c{i}, label %step{i}, label %join{i + 1}
step{i}:
  call void @leaf(i64 %n{i})
  %s{i} = add i64 %n{i}, 1
  br label %join{i + 1}""")
print("""join16:
  %last = phi i64 [ %n15, %join15 ], [ %s15, %step15 ]
  call void @poll()
  call void @leaf(i64 %last)
  ret void
}""")
EOF
HELIX_SP_PLUGIN_STATS=1 "$OPT" -load-pass-plugin="$PLUGIN" -passes='default<O0>' -S \
  "$WORK_DIR/pinned.ll" -o "$WORK_DIR/pinned.out.ll" 2> "$WORK_DIR/pinned.log"
"$OPT" -passes=verify -disable-output "$WORK_DIR/pinned.out.ll"
for fn in cursor chained from_end smaller two_cursors two_choices sum twice \
  lanes passed passed_either choices; do
  if ! sed -n "/^define void @$fn(/,/^}/p" "$WORK_DIR/pinned.out.ll" |
    grep 'gc.statepoint' | grep -q 'helix.rawpin'; then
    echo "FAIL: $fn: the object of a number that is left can move" >&2
    exit 1
  fi
done
body() { sed -n "/^define void @$1(/,/^}/p" "$WORK_DIR/pinned.out.ll"; }
for fn in distance distance_not; do
  if [ "$(body $fn | grep -c ptrtoint)" != 2 ] || body $fn | grep -q rawpin; then
    echo "FAIL: $fn: the distance is computed again" >&2
    exit 1
  fi
done
# What is pinned is the object, not where the number points to.
if ! body from_end | grep -q 'ptrtoint ptr addrspace(1) %a to i64'; then
  echo "FAIL: from_end: the object is not the one that is pinned" >&2
  exit 1
fi
for fn in two_cursors:2 two_choices:2 sum:2 lanes:4; do
  pins=$(body ${fn%:*} | grep -c 'inttoptr i64 .* to ptr addrspace(1)')
  if [ "$pins" != "${fn#*:}" ]; then
    echo "FAIL: ${fn%:*}: $pins objects pinned, expected ${fn#*:}" >&2
    exit 1
  fi
done
# The number of copies has a limit.
size=$(wc -l < "$WORK_DIR/pinned.out.ll")
if [ "$size" -gt 1200 ]; then
  echo "FAIL: chained merges and choices: $size lines" >&2
  exit 1
fi

# There is a second way to read an address since LLVM 22.
if [ "$LLVM_MAJOR" -ge 22 ]; then
  sed 's/ptrtoint \(ptr[^,]*\) to i64/ptrtoaddr \1 to i64/' "$WORK_DIR/pinned.ll" \
    > "$WORK_DIR/address.ll"
  "$OPT" -load-pass-plugin="$PLUGIN" -passes='default<O0>' -S \
    "$WORK_DIR/address.ll" -o "$WORK_DIR/address.out.ll" 2> /dev/null
  for file in pinned address; do
    grep -c 'gc.statepoint.*helix.rawpin' "$WORK_DIR/$file.out.ll"
  done > "$WORK_DIR/pins"
  if [ "$(uniq "$WORK_DIR/pins" | wc -l)" != 1 ]; then
    echo "FAIL: ptrtoaddr is not taken for an address" >&2
    exit 1
  fi
fi

# The loop without a safepoint computes the address once, ahead of it.
loop=$(sed -n '/^define void @no_poll/,/^}/p' "$WORK_DIR/O0.ll" | sed -n '/^loop:/,/^exit:/p')
if printf '%s\n' "$loop" | grep -q ptrtoint; then
  echo "FAIL: no_poll: the loop computes the address again" >&2
  exit 1
fi

# Neither is what the program counted.
for fn in kept_count:1 kept_hash:1 kept_distance:2 kept_offset:2; do
  reads=$(sed -n "/^define .*@${fn%:*}(/,/^}/p" "$WORK_DIR/O0.ll" |
    grep -c ptrtoint)
  if [ "$reads" != "${fn#*:}" ]; then
    echo "FAIL: ${fn%:*}: $reads addresses read, expected ${fn#*:}" >&2
    exit 1
  fi
done

# So does a merged number that nothing uses past a safepoint.
if ! sed -n '/^define void @merged_fresh/,/^}/p' "$WORK_DIR/O0.ll" |
  grep -q 'phi i64'; then
  echo "FAIL: merged_fresh: the merged number is gone" >&2
  exit 1
fi

echo "PASS: address bits (LLVM $LLVM_MAJOR)"

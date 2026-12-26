#!/usr/bin/env sh
# Inline allocations of the statepoint plugin: when the declaration of the
# allocator names the current thread of the runtime, a small allocation takes
# the object out of the buffer of that thread in the caller, and the call with
# its statepoint moves to a cold block. Checks the rewritten module, then runs
# it natively with room in the buffer, without, and without a thread.
set -eu

SCRIPT_DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
LLVM_BIN="${LLVM_BIN:-/usr/lib/llvm-16/bin}"
LLVM_MAJOR="${LLVM_MAJOR:-16}"
OPT="$LLVM_BIN/opt"
LLC="$LLVM_BIN/llc"
CLANG="$LLVM_BIN/clang"

for tool in "$OPT" "$LLC" "$CLANG"; do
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

fail() {
  echo "FAIL: $1" >&2
  exit 1
}

# `rewrite <name> <pipeline>`: $name.ll -> $name.out.ll, verified.
rewrite() {
  "$OPT" -load-pass-plugin="$PLUGIN" -passes="$2" -S "$WORK_DIR/$1.ll" \
    -o "$WORK_DIR/$1.out.ll"
  "$OPT" -passes=verify -disable-output "$WORK_DIR/$1.out.ll"
}

# `body <module> <function>`: the text of a function.
body() {
  sed -n "/^define .*@$2(/,/^}/p" "$WORK_DIR/$1.out.ll"
}

bumps() {
  grep -c 'store atomic i64 .* monotonic, align 8' "$WORK_DIR/$1.out.ll" || true
}

# `thread_reads <module> <first instruction>`
thread_reads() {
  grep -c "call ptr asm sideeffect \"$2" "$WORK_DIR/$1.out.ll" || true
}

ATTRS='"helix-alloc-thread"="thread_now" "helix-alloc-thread-kind"="tls" "helix-alloc-class-base"="class_base"'

cat > "$WORK_DIR/allocs.ll" << EOF2
target triple = "x86_64-unknown-linux-gnu"

; The class of @pair is a part of the block that starts at the base, the one
; of @other is not.
@class_base = global [8 x i64] zeroinitializer
@pair = alias i64, getelementptr (i8, ptr @class_base, i64 24)
@other = external global i64

declare ptr @scalanative_GC_alloc_small(ptr, i64) $ATTRS
declare void @fail_with(ptr addrspace(1))
declare i32 @__gxx_personality_v0(...)

; A list of n cells. The head is live across each allocation.
define ptr addrspace(1) @cells(i64 %n) gc "statepoint-example" {
entry:
  br label %loop
loop:
  %i = phi i64 [ 0, %entry ], [ %i.next, %loop ]
  %head = phi ptr addrspace(1) [ null, %entry ], [ %cell, %loop ]
  %cell = call ptr addrspace(1) @scalanative_GC_alloc_small(ptr @pair, i64 24)
  %next = getelementptr i8, ptr addrspace(1) %cell, i64 8
  store ptr addrspace(1) %head, ptr addrspace(1) %next
  %value = getelementptr i8, ptr addrspace(1) %cell, i64 16
  store i64 %i, ptr addrspace(1) %value
  %i.next = add i64 %i, 1
  %c = icmp slt i64 %i.next, %n
  br i1 %c, label %loop, label %exit
exit:
  ret ptr addrspace(1) %cell
}

; Two allocations in the entry block, and a size that has to be rounded up.
define ptr addrspace(1) @two() gc "statepoint-example" {
entry:
  %a = call ptr addrspace(1) @scalanative_GC_alloc_small(ptr @other, i64 13)
  %slot = alloca i64, align 8
  %b = call ptr addrspace(1) @scalanative_GC_alloc_small(ptr @pair, i64 16)
  %f = getelementptr i8, ptr addrspace(1) %b, i64 8
  store ptr addrspace(1) %a, ptr addrspace(1) %f
  store volatile i64 1, ptr %slot
  ret ptr addrspace(1) %b
}

; The handler sees %a, wherever the invoked allocation left it.
define ptr addrspace(1) @invoked(ptr addrspace(1) %a) gc "statepoint-example" personality ptr @__gxx_personality_v0 {
entry:
  %b = invoke ptr addrspace(1) @scalanative_GC_alloc_small(ptr @pair, i64 16)
         to label %done unwind label %lp
done:
  %f = getelementptr i8, ptr addrspace(1) %b, i64 8
  store ptr addrspace(1) %a, ptr addrspace(1) %f
  ret ptr addrspace(1) %b
lp:
  %e = landingpad { ptr, i32 } cleanup
  ret ptr addrspace(1) %a
}

; These stay calls: an exception, a size that is not known or too large, a
; function that has to stay small, one without the GC strategy.
define ptr addrspace(1) @small() optsize gc "statepoint-example" {
entry:
  %x = call ptr addrspace(1) @scalanative_GC_alloc_small(ptr @pair, i64 16)
  ret ptr addrspace(1) %x
}
define void @throws() gc "statepoint-example" {
entry:
  %x = call ptr addrspace(1) @scalanative_GC_alloc_small(ptr @pair, i64 16)
  call void @fail_with(ptr addrspace(1) %x)
  unreachable
}
define ptr addrspace(1) @sized(i64 %n) gc "statepoint-example" {
entry:
  %x = call ptr addrspace(1) @scalanative_GC_alloc_small(ptr @pair, i64 %n)
  ret ptr addrspace(1) %x
}
define ptr addrspace(1) @large() gc "statepoint-example" {
entry:
  %x = call ptr addrspace(1) @scalanative_GC_alloc_small(ptr @pair, i64 8200)
  ret ptr addrspace(1) %x
}
define ptr addrspace(1) @plain() {
entry:
  %x = call ptr addrspace(1) @scalanative_GC_alloc_small(ptr @pair, i64 16)
  ret ptr addrspace(1) %x
}
EOF2

# ---------------------------------------------------------------------------
# Every small allocation of a statepoint function bumps the cursor inline; the
# call that is left sits in a block of its own.
# ---------------------------------------------------------------------------
for pipeline in 'default<O0>' 'default<O2>'; do
  rewrite allocs "$pipeline"
  [ "$(bumps allocs)" = 4 ] ||
    fail "allocs $pipeline: expected 4 inline allocations, got $(bumps allocs)"
  for f in cells two invoked; do
    BAD=$(body allocs $f | awk '
      /^[A-Za-z0-9._]+:/ { label = $1; next }
      /gc\.statepoint.*@scalanative_GC_alloc_small/ {
        if (label !~ /^alloc\.slow/) bad++
      }
      END { print bad + 0 }
    ')
    [ "$BAD" = 0 ] ||
      fail "allocs $pipeline: $BAD statepoints of @$f are outside alloc.slow"
  done
  for f in throws sized large small plain; do
    if body allocs $f | grep -q 'thread_now'; then
      fail "allocs $pipeline: @$f reads the thread"
    fi
  done
  # What is live across the allocation is only relocated on the slow path.
  body allocs cells | grep -q 'phi ptr addrspace(1) .*%alloc.fast' ||
    fail "allocs $pipeline: nothing merges the two paths of @cells"
  # One read of the thread for each allocation, never shared or moved.
  READS=$(thread_reads allocs 'movq %fs:')
  [ "$READS" = 4 ] ||
    fail "allocs $pipeline: expected 4 reads of the thread, got $READS"
  # The class in the block of the base is a constant, the other one is not.
  grep -q 'store i32 24, ptr addrspace(1)' "$WORK_DIR/allocs.out.ll" ||
    fail "allocs $pipeline: the class of @pair is not a constant"
  body allocs two | grep -q '@other' ||
    fail "allocs $pipeline: the class of @other is gone"
  cp "$WORK_DIR/allocs.out.ll" "$WORK_DIR/allocs.$(echo "$pipeline" | tr -dc 'O0-9').ll"
done
body allocs two | awk '/^  br / { branched = 1 } / = alloca / { if (branched) bad = 1 } END { exit bad }' ||
  fail "two: a stack slot moved behind a branch"
echo "PASS: allocations_bump_inline"

# ---------------------------------------------------------------------------
# A build without threads reads a plain variable.
# ---------------------------------------------------------------------------
sed 's/"helix-alloc-thread-kind"="tls"/"helix-alloc-thread-kind"="global"/' \
  "$WORK_DIR/allocs.ll" > "$WORK_DIR/single.ll"
for level in O0 O2; do
  rewrite single "default<$level>"
  [ "$(bumps single)" = 4 ] || fail "single $level: allocations stayed calls"
  if grep -q 'asm sideeffect\|thread_local' "$WORK_DIR/single.out.ll"; then
    fail "single $level: reads a thread-local"
  fi
  cp "$WORK_DIR/single.out.ll" "$WORK_DIR/single.$level.ll"
done
echo "PASS: allocations_without_threads"

# ---------------------------------------------------------------------------
# 64-bit ARM reads the thread its own way. The assembler has to accept it.
# ---------------------------------------------------------------------------
sed 's/x86_64-unknown-linux-gnu/aarch64-unknown-linux-gnu/' \
  "$WORK_DIR/allocs.ll" > "$WORK_DIR/arm.ll"
for level in O0 O2; do
  rewrite arm "default<$level>"
  [ "$(bumps arm)" = 4 ] || fail "arm $level: allocations stayed calls"
  [ "$(thread_reads arm 'mrs $0, tpidr_el0')" = 4 ] ||
    fail "arm $level: does not read the thread register"
  cp "$WORK_DIR/arm.out.ll" "$WORK_DIR/arm.$level.ll"
  if "$LLC" --version | grep -q ' aarch64 '; then
    "$LLC" -O2 -relocation-model=pic -filetype=obj "$WORK_DIR/arm.$level.ll" \
      -o "$WORK_DIR/arm.$level.o" || fail "arm $level: does not assemble"
  fi
done
echo "PASS: allocations_on_arm"

# ---------------------------------------------------------------------------
# Without the attributes, on another target, or when the name is taken by a
# variable of another kind, allocations stay calls.
# ---------------------------------------------------------------------------
stays_calls() {
  rewrite "$1" 'default<O2>'
  [ "$(bumps "$1")" = 0 ] || fail "$1: allocations were inlined"
}
sed 's/ "helix-alloc-[a-z-]*"="[a-z_]*"//g' "$WORK_DIR/allocs.ll" > "$WORK_DIR/unnamed.ll"
stays_calls unnamed
sed 's/ "helix-alloc-class-base"="[a-z_]*"//' "$WORK_DIR/allocs.ll" > "$WORK_DIR/no_base.ll"
stays_calls no_base
sed 's/x86_64-unknown-linux-gnu/x86_64-apple-macosx13.0.0/' "$WORK_DIR/allocs.ll" > "$WORK_DIR/other_os.ll"
stays_calls other_os
sed 's/x86_64-unknown-linux-gnu/riscv64-unknown-linux-gnu/' "$WORK_DIR/allocs.ll" > "$WORK_DIR/other_arch.ll"
stays_calls other_arch
sed 's/x86_64-unknown-linux-gnu/aarch64-unknown-linux-android/' "$WORK_DIR/allocs.ll" > "$WORK_DIR/android.ll"
stays_calls android
{
  cat "$WORK_DIR/allocs.ll"
  echo '@thread_now = external global ptr'
  echo 'define ptr @reads_other() {'
  echo '  %v = load ptr, ptr @thread_now'
  echo '  ret ptr %v'
  echo '}'
} > "$WORK_DIR/other_kind.ll"
stays_calls other_kind
echo "PASS: allocations_stay_calls"

# ---------------------------------------------------------------------------
# Run it: no call while there is room, one call per object without room or
# without a thread, and the same objects either way.
# ---------------------------------------------------------------------------
cat > "$WORK_DIR/driver.c" << 'EOF2'
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct {
    uintptr_t cursor, limit;
} Thread;
typedef struct Cell {
    uint32_t lock;
    int32_t cls;
    struct Cell *next;
    int64_t value;
} Cell;

THREAD_LOCAL Thread *thread_now;
extern char class_base[];
int64_t other;
static long calls;
static char heap[1 << 16] __attribute__((aligned(8)));
static uintptr_t top;

void fail_with(void *p) { abort(); }
// Named by the module, never called: nothing here unwinds.
int __gxx_personality_v0(void) { return 0; }

void *scalanative_GC_alloc_small(void *cls, size_t size) {
    calls++;
    Cell *c = calloc(1, (size + 7) & ~(size_t)7);
    c->cls = (int32_t)((char *)cls - class_base);
    return c;
}

Cell *cells(long n);
Cell *two(void);
Cell *invoked(Cell *a);

static int check(const char *what, long got, long want) {
    if (got == want) return 0;
    fprintf(stderr, "%s: got %ld, want %ld\n", what, got, want);
    return 1;
}

static int run(long room, int hasThread, long wantCalls) {
    Thread t;
    int bad = 0;
    memset(heap, 0, sizeof heap);
    t.cursor = (uintptr_t)heap;
    t.limit = t.cursor + room;
    thread_now = hasThread ? &t : NULL;
    calls = 0;
    Cell *c = cells(100);
    for (long i = 99; i >= 0; i--, c = c->next) {
        bad |= check("cell value", c->value, i);
        bad |= check("cell class", c->cls, 24);
        bad |= check("cell lock", c->lock, 0);
    }
    bad |= check("end of the list", (long)c, 0);
    Cell *b = two();
    bad |= check("class of the outer object", b->cls, 24);
    bad |= check("class of the inner object", b->next->cls,
                 (int32_t)((char *)&other - class_base));
    Cell *d = invoked(b);
    bad |= check("field of the invoked object", (long)d->next, (long)b);
    bad |= check("calls", calls, wantCalls);
    if (hasThread && !wantCalls)
        bad |= check("bytes", (long)(t.cursor - (uintptr_t)heap),
                     100 * 24 + 16 + 16 + 16);
    bad |= check("limit kept", t.cursor <= t.limit || !hasThread, 1);
    return bad;
}

int main(void) {
    int bad = 0;
    bad |= run(sizeof heap, 1, 0);
    // Exactly enough, and one word short of it.
    bad |= run(100 * 24 + 48, 1, 0);
    bad |= run(100 * 24 + 40, 1, 1);
    bad |= run(24, 1, 102);
    bad |= run(0, 1, 103);
    bad |= run(0, 0, 103);
    return bad;
}
EOF2

case "$(uname -s)-$(uname -m)" in
  Linux-x86_64) NATIVE=allocs ;;
  Linux-aarch64) NATIVE=arm ;;
  *) NATIVE= ;;
esac
if [ -n "$NATIVE" ]; then
  for level in O0 O2; do
    for pie in -no-pie -pie; do
      pic=-fno-pic
      [ $pie = -no-pie ] || pic=-fPIE
      "$CLANG" -O1 -Wno-override-module $pic $pie \
        -DTHREAD_LOCAL=_Thread_local -o "$WORK_DIR/run" \
        "$WORK_DIR/$NATIVE.$level.ll" "$WORK_DIR/driver.c" 2> "$WORK_DIR/cc.log" ||
        { cat "$WORK_DIR/cc.log" >&2; fail "run $level $pie: does not compile"; }
      "$WORK_DIR/run" || fail "run $level $pie: wrong objects or call count"
    done
    "$CLANG" -O1 -Wno-override-module -no-pie -DTHREAD_LOCAL= \
      -o "$WORK_DIR/run" "$WORK_DIR/single.$level.ll" "$WORK_DIR/driver.c" \
      2> "$WORK_DIR/cc.log" ||
      { cat "$WORK_DIR/cc.log" >&2; fail "run single $level: does not compile"; }
    "$WORK_DIR/run" || fail "run single $level: wrong objects or call count"
  done
  echo "PASS: allocations_run"
else
  echo "SKIP: allocations_run (needs Linux on x86-64 or ARM64)"
fi

echo "ALL PASS"

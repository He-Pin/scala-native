#!/usr/bin/env sh
# Inline allocations of the statepoint plugin: when the declaration of the
# allocator names the current thread of the runtime, a small allocation takes
# the object out of the buffer of that thread in the caller, and the call with
# its statepoint moves to a cold block. An array does the same when its element
# size is known, whatever its length. Checks the rewritten module, then runs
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

PINNED='"helix-alloc-pinned-class"="blob"'

cat > "$WORK_DIR/allocs.ll" << EOF2
target triple = "x86_64-unknown-linux-gnu"

; The class of @pair is a part of the block that starts at the base, the one
; of @other is not.
@class_base = global [8 x i64] zeroinitializer
@pair = alias i64, getelementptr (i8, ptr @class_base, i64 24)
@other = external global i64

@ints = alias i64, getelementptr (i8, ptr @class_base, i64 32)
; Arrays of bytes that never move.
@blob = alias i64, getelementptr (i8, ptr @class_base, i64 40)

declare ptr @scalanative_GC_alloc_small(ptr, i64) $ATTRS
declare ptr @scalanative_GC_alloc_array(ptr, i64, i64) $ATTRS $PINNED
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

; Arrays: of a known length, of any length, of bytes.
define ptr addrspace(1) @ints5() gc "statepoint-example" {
entry:
  %x = call ptr addrspace(1) @scalanative_GC_alloc_array(ptr @ints, i64 5, i64 4)
  ret ptr addrspace(1) %x
}
define ptr addrspace(1) @longs(i64 %n, ptr addrspace(1) %live) gc "statepoint-example" {
entry:
  %x = call ptr addrspace(1) @scalanative_GC_alloc_array(ptr @ints, i64 %n, i64 8)
  %f = getelementptr i8, ptr addrspace(1) %live, i64 8
  store ptr addrspace(1) %x, ptr addrspace(1) %f
  ret ptr addrspace(1) %x
}
define ptr addrspace(1) @bytes(i64 %n) gc "statepoint-example" {
entry:
  %x = call ptr addrspace(1) @scalanative_GC_alloc_array(ptr @pair, i64 %n, i64 1)
  ret ptr addrspace(1) %x
}

; Calls: an array that never moves, by its name and by its place, one of bytes
; that may be such an array, one that is too long, an unknown element size.
define ptr addrspace(1) @blobs(i64 %n) gc "statepoint-example" {
entry:
  %x = call ptr addrspace(1) @scalanative_GC_alloc_array(ptr @blob, i64 %n, i64 1)
  ret ptr addrspace(1) %x
}
define ptr addrspace(1) @blob_place(i64 %n) gc "statepoint-example" {
entry:
  %x = call ptr addrspace(1) @scalanative_GC_alloc_array(ptr getelementptr (i8, ptr @class_base, i64 40), i64 %n, i64 1)
  ret ptr addrspace(1) %x
}
define ptr addrspace(1) @some_bytes(ptr %class, i64 %n) gc "statepoint-example" {
entry:
  %x = call ptr addrspace(1) @scalanative_GC_alloc_array(ptr %class, i64 %n, i64 1)
  ret ptr addrspace(1) %x
}
define ptr addrspace(1) @too_long() gc "statepoint-example" {
entry:
  %x = call ptr addrspace(1) @scalanative_GC_alloc_array(ptr @ints, i64 8193, i64 4)
  ret ptr addrspace(1) %x
}
define ptr addrspace(1) @strided(i64 %n, i64 %stride) gc "statepoint-example" {
entry:
  %x = call ptr addrspace(1) @scalanative_GC_alloc_array(ptr @ints, i64 %n, i64 %stride)
  ret ptr addrspace(1) %x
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
  [ "$(bumps allocs)" = 7 ] ||
    fail "allocs $pipeline: expected 7 inline allocations, got $(bumps allocs)"
  for f in cells two invoked ints5 longs bytes; do
    BAD=$(body allocs $f | awk '
      /^[A-Za-z0-9._]+:/ { label = $1; next }
      /gc\.statepoint.*@scalanative_GC_alloc_(small|array)/ {
        if (label !~ /^alloc\.slow/) bad++
      }
      END { print bad + 0 }
    ')
    [ "$BAD" = 0 ] ||
      fail "allocs $pipeline: $BAD statepoints of @$f are outside alloc.slow"
  done
  for f in throws sized large small plain blobs blob_place some_bytes \
    too_long strided; do
    if body allocs $f | grep -q 'thread_now'; then
      fail "allocs $pipeline: @$f reads the thread"
    fi
  done
  # What is live across the allocation is only relocated on the slow path.
  body allocs cells | grep -q 'phi ptr addrspace(1) .*%alloc.fast' ||
    fail "allocs $pipeline: nothing merges the two paths of @cells"
  # One read of the thread for each allocation, never shared or moved.
  READS=$(thread_reads allocs 'movq %fs:')
  [ "$READS" = 7 ] ||
    fail "allocs $pipeline: expected 7 reads of the thread, got $READS"
  # Only an array of an unknown length compares it with the longest one.
  body allocs longs | grep -q '8192\|8193' ||
    fail "allocs $pipeline: @longs takes an array of any length"
  if body allocs ints5 | grep -q ' mul \|8192\|8193'; then
    fail "allocs $pipeline: @ints5 computes a size that is known"
  fi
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
# Arrays without references go to the buffer of the thread only below the size
# from which on the runtime keeps them apart: 504 bytes with a limit of 512.
# ---------------------------------------------------------------------------
LEAF='"helix-alloc-leaf-bytes"="512" "helix-alloc-leaf-classes"="unknown,ints"'
# `leaf_module <name> <attributes>`
leaf_module() {
  {
    cat << EOF2
target triple = "x86_64-unknown-linux-gnu"
@class_base = global [8 x i64] zeroinitializer
@refs = alias i64, getelementptr (i8, ptr @class_base, i64 24)
@ints = alias i64, getelementptr (i8, ptr @class_base, i64 32)
declare ptr @scalanative_GC_alloc_array(ptr, i64, i64) $ATTRS $PINNED $2
EOF2
    # The name, the parameters, the class, the length and the element size.
    while IFS='|' read -r name params class length stride; do
      echo "define ptr addrspace(1) @$name($params) gc \"statepoint-example\" {"
      echo "  %x = call ptr addrspace(1) @scalanative_GC_alloc_array(ptr $class, i64 $length, i64 $stride)"
      echo '  ret ptr addrspace(1) %x'
      echo '}'
    done << 'EOF2'
below|i64 %n|@ints|61|8
at|i64 %n|@ints|62|8
rounded_up|i64 %n|@ints|489|1
at_place|i64 %n|getelementptr (i8, ptr @class_base, i64 32)|62|8
refs_at|i64 %n|@refs|62|8
any_longs|i64 %n|@ints|%n|8
any_bytes|i64 %n|@ints|%n|1
any_refs|i64 %n|@refs|%n|8
any_class|ptr %c, i64 %n|%c|%n|8
EOF2
  } > "$WORK_DIR/$1.ll"
}
# `longest <module> <function>`: the length that a function compares with.
longest() {
  body "$1" "$2" |
    sed -n 's/.*icmp ul[te] i64 .*, \([0-9]*\)$/\1/p' | sort -n | tail -1
}
leaf_module leaf "$LEAF"
rewrite leaf 'default<O0>'
for f in below refs_at any_longs any_bytes any_refs any_class; do
  body leaf $f | grep -q 'thread_now' || fail "leaf: @$f stayed a call"
done
for f in at rounded_up at_place; do
  if body leaf $f | grep -q 'thread_now'; then
    fail "leaf: @$f takes an array that the runtime keeps apart"
  fi
done
for expected in any_longs:61 any_bytes:488 any_refs:8192 any_class:61; do
  GOT=$(longest leaf "${expected%:*}")
  [ "$GOT" = "${expected#*:}" ] ||
    fail "leaf: @${expected%:*} takes up to '$GOT' elements"
done
# No limit without the attributes, no inline arrays with half of them or with
# a limit that makes no sense.
leaf_module leaf_none ''
rewrite leaf_none 'default<O0>'
[ "$(bumps leaf_none)" = 9 ] ||
  fail "leaf_none: expected 9 inline allocations, got $(bumps leaf_none)"
[ "$(longest leaf_none any_longs)" = 8192 ] || fail "leaf_none: has a limit"
for limit in none 510 x 24; do
  attrs=$(echo "$LEAF" | sed "s/512/$limit/")
  [ $limit != none ] || attrs='"helix-alloc-leaf-bytes"="512"'
  leaf_module leaf_bad "$attrs"
  rewrite leaf_bad 'default<O0>'
  [ "$(bumps leaf_bad)" = 0 ] || fail "leaf_bad $attrs: arrays were inlined"
done
echo "PASS: arrays_without_references"

# ---------------------------------------------------------------------------
# A runtime that aligns objects to 16 bytes gets the sizes that it works with.
# ---------------------------------------------------------------------------
# `aligned <module> <alignment>`
aligned() {
  sed "s/\"helix-alloc-class-base\"/\"helix-alloc-alignment\"=\"$2\" &/" \
    "$WORK_DIR/allocs.ll" > "$WORK_DIR/$1.ll"
  rewrite "$1" 'default<O0>'
}
# `bump_of <module> <function>`: the constant sizes that a function takes.
bump_of() {
  body "$1" "$2" | sed -n 's/.* = add i64 %cursor[0-9]*, \([0-9]*\)$/\1/p' |
    grep -v '^288$' | sort -n | uniq | tr '\n' ' '
}
aligned by8 8
aligned by16 16
[ "$(bumps by8)" = 7 ] || fail "by8: allocations stayed calls"
[ "$(bumps by16)" = 7 ] || fail "by16: allocations stayed calls"
for expected in by8:cells:24 by16:cells:32 by8:ints5:40 by16:ints5:48; do
  IFS=: read -r module function size << EOF2
$expected
EOF2
  [ "$(bump_of $module $function)" = "$size " ] ||
    fail "$module: @$function takes $(bump_of $module $function), not $size"
done
for bad in 0 4 24 x; do
  aligned by_bad $bad
  [ "$(bumps by_bad)" = 0 ] || fail "alignment $bad: allocations were inlined"
done
leaf_module leaf16 "$LEAF \"helix-alloc-alignment\"=\"16\""
rewrite leaf16 'default<O0>'
[ "$(longest leaf16 any_longs)" = 60 ] ||
  fail "leaf16: longs up to $(longest leaf16 any_longs), not 60"
body leaf16 below | grep -q 'thread_now' &&
  fail "leaf16: @below takes 512 bytes from the buffer"
echo "PASS: objects_aligned_to_16"

# ---------------------------------------------------------------------------
# A build without threads reads a plain variable.
# ---------------------------------------------------------------------------
sed 's/"helix-alloc-thread-kind"="tls"/"helix-alloc-thread-kind"="global"/' \
  "$WORK_DIR/allocs.ll" > "$WORK_DIR/single.ll"
for level in O0 O2; do
  rewrite single "default<$level>"
  [ "$(bumps single)" = 7 ] || fail "single $level: allocations stayed calls"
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
  [ "$(bumps arm)" = 7 ] || fail "arm $level: allocations stayed calls"
  [ "$(thread_reads arm 'mrs $0, tpidr_el0')" = 7 ] ||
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
# Arrays need the name of the class that never moves, objects do not.
sed 's/ "helix-alloc-pinned-class"="blob"//' "$WORK_DIR/allocs.ll" > "$WORK_DIR/no_pinned.ll"
rewrite no_pinned 'default<O2>'
[ "$(bumps no_pinned)" = 4 ] || fail "no_pinned: arrays were inlined"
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

typedef struct Array {
    uint32_t lock;
    int32_t cls, length, stride;
} Array;

void *scalanative_GC_alloc_array(void *cls, size_t length, size_t stride) {
    calls++;
    // A length no array can have: the caller must have left it to the call.
    if (length > 1 << 20) return NULL;
    Array *a = calloc(1, (sizeof *a + length * stride + 7) & ~(size_t)7);
    a->cls = (int32_t)((char *)cls - class_base);
    a->length = (int32_t)length;
    a->stride = (int32_t)stride;
    return a;
}

Cell *cells(long n);
Array *ints5(void);
Array *longs(long n, Cell *live);
Array *bytes(long n);
Array *blobs(long n);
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

static int is(const char *what, Array *a, int cls, int length, int stride) {
    int bad = 0;
    bad |= check(what, a->lock, 0);
    bad |= check(what, a->cls, cls);
    bad |= check(what, a->length, length);
    return bad | check(what, a->stride, stride);
}

static int arrays(long room, int hasThread, long wantCalls, long wantBytes) {
    Thread t;
    Cell live;
    int bad = 0;
    memset(heap, 0, sizeof heap);
    t.cursor = (uintptr_t)heap;
    t.limit = t.cursor + room;
    thread_now = hasThread ? &t : NULL;
    calls = 0;
    bad |= is("ints", ints5(), 32, 5, 4);
    bad |= is("no longs", longs(0, &live), 32, 0, 8);
    Array *a = longs(3, &live);
    bad |= is("longs", a, 32, 3, 8);
    bad |= check("live object", (long)live.next, (long)a);
    bad |= is("bytes", bytes(9), 24, 9, 1);
    bad |= check("calls for arrays", calls, wantCalls);
    bad |= check("bytes of arrays", (long)(t.cursor - (uintptr_t)heap),
                 wantBytes);
    // One that never moves always takes the call.
    bad |= is("blob", blobs(8), 40, 8, 1);
    bad |= check("calls for blobs", calls, wantCalls + 1);
    return bad | check("bytes of blobs", (long)(t.cursor - (uintptr_t)heap),
                       wantBytes);
}

// The longest array that fits, one more, and lengths whose size wraps around.
static int lengths(void) {
    static char room[8192 * 8 + 64] __attribute__((aligned(8)));
    const long over[] = {8193, 1L << 61, (1L << 61) - 2, -1, -2};
    Thread t = {(uintptr_t)room, (uintptr_t)room + sizeof room};
    Cell live;
    int bad = 0;
    thread_now = &t;
    calls = 0;
    bad |= is("longest", longs(8192, &live), 32, 8192, 8);
    bad |= check("calls for the longest", calls, 0);
    bad |= check("bytes of the longest", (long)(t.cursor - (uintptr_t)room),
                 8192 * 8 + 16);
    for (int i = 0; i < 5; i++) {
        t.cursor = (uintptr_t)room;
        calls = 0;
        longs(over[i], &live);
        bad |= check("calls for a longer one", calls, 1);
        bad |= check("bytes of a longer one",
                     (long)(t.cursor - (uintptr_t)room), 0);
    }
    return bad;
}

int main(void) {
    int bad = 0;
    // 40 bytes, 16, 40 and 32.
    bad |= arrays(sizeof heap, 1, 0, 128);
    bad |= arrays(128, 1, 0, 128);
    bad |= arrays(120, 1, 1, 96);
    bad |= arrays(8, 1, 4, 0);
    bad |= arrays(0, 0, 4, 0);
    bad |= lengths();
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

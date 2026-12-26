#!/usr/bin/env sh
# Inline polls of the statepoint plugin: when the declaration of the poll
# names the flag it reads, a poll becomes a load and a test of that flag, and
# the call with its statepoint moves to a cold block. Checks the rewritten
# module, then runs it natively with the flag clear and set.
set -eu

SCRIPT_DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
LLVM_BIN="${LLVM_BIN:-/usr/lib/llvm-16/bin}"
LLVM_MAJOR="${LLVM_MAJOR:-16}"
OPT="$LLVM_BIN/opt"
CLANG="$LLVM_BIN/clang"

for tool in "$OPT" "$CLANG"; do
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

flag_loads() {
  grep -c 'load volatile i8, ptr @HelixSynchronizer_stopThreads' \
    "$WORK_DIR/$1.out.ll" || true
}

cat > "$WORK_DIR/polls.ll" << 'EOF'
declare void @scalanative_GC_yield() "helix-poll-flag"="HelixSynchronizer_stopThreads"
declare ptr addrspace(1) @step(ptr addrspace(1))
declare i32 @__gxx_personality_v0(...)

; One poll on entry, two values live across it.
define i64 @sum_two(ptr addrspace(1) %a, ptr addrspace(1) %b) gc "statepoint-example" {
entry:
  call void @scalanative_GC_yield()
  %x = load i64, ptr addrspace(1) %a
  %y = load i64, ptr addrspace(1) %b
  %s = add i64 %x, %y
  ret i64 %s
}

; One poll on entry and one on each turn of a loop that also makes a call.
define i64 @walk(ptr addrspace(1) %a, i64 %n) gc "statepoint-example" {
entry:
  call void @scalanative_GC_yield()
  br label %loop
loop:
  %i = phi i64 [ 0, %entry ], [ %i.next, %loop ]
  %cur = phi ptr addrspace(1) [ %a, %entry ], [ %next, %loop ]
  %next = call ptr addrspace(1) @step(ptr addrspace(1) %cur)
  %i.next = add i64 %i, 1
  call void @scalanative_GC_yield()
  %c = icmp slt i64 %i.next, %n
  br i1 %c, label %loop, label %exit
exit:
  %v = load i64, ptr addrspace(1) %next
  ret i64 %v
}

; Two polls in one block.
define i64 @twice(ptr addrspace(1) %a) gc "statepoint-example" {
entry:
  call void @scalanative_GC_yield()
  %x = load i64, ptr addrspace(1) %a
  call void @scalanative_GC_yield()
  %y = load i64, ptr addrspace(1) %a
  %s = add i64 %x, %y
  ret i64 %s
}

; Not compiled for the statepoint strategy: its poll stays a call.
define void @runtime_wait() {
entry:
  call void @scalanative_GC_yield()
  ret void
}

; An invoked poll stays as it is.
define void @invoked() gc "statepoint-example" personality ptr @__gxx_personality_v0 {
entry:
  invoke void @scalanative_GC_yield() to label %done unwind label %lp
done:
  ret void
lp:
  %e = landingpad { ptr, i32 } cleanup
  ret void
}
EOF

# ---------------------------------------------------------------------------
# Every plain poll of a statepoint function reads the flag; the call that is
# left sits in a block of its own.
# ---------------------------------------------------------------------------
for pipeline in 'default<O0>' 'default<O2>'; do
  rewrite polls "$pipeline"
  LOADS=$(flag_loads polls)
  [ "$LOADS" = 5 ] ||
    fail "polls $pipeline: expected 5 loads of the flag, got $LOADS"
  grep -q '^@HelixSynchronizer_stopThreads = external global i8' \
    "$WORK_DIR/polls.out.ll" ||
    fail "polls $pipeline: the flag is not declared as a byte"
  # Each statepoint of the poll in a function with inline polls is the first
  # instruction of a block reached only when the flag is set.
  BAD=$(awk '
    /^define /                      { fn = $0 }
    /^[A-Za-z0-9._]+:/              { label = $1; first = 1; next }
    /gc\.statepoint.*@scalanative_GC_yield/ {
      if (fn !~ /@invoked/ && (label !~ /^poll\.slow/ || !first)) bad++
    }
    NF > 0                          { first = 0 }
    END                             { print bad + 0 }
  ' "$WORK_DIR/polls.out.ll")
  [ "$BAD" = 0 ] ||
    fail "polls $pipeline: $BAD poll statepoints are outside a poll.slow block"
  # The branch to the call is marked as almost never taken.
  grep -q 'br i1 %[0-9a-z.]*, label %poll.slow[0-9]*, label %poll.cont[0-9]*, !prof' \
    "$WORK_DIR/polls.out.ll" ||
    fail "polls $pipeline: the branch to the poll call carries no weights"
  sed -n '/^define void @runtime_wait/,/^}/p' "$WORK_DIR/polls.out.ll" |
    grep -q 'call void @scalanative_GC_yield()' ||
    fail "polls $pipeline: the poll of a function without the GC strategy changed"
  if sed -n '/^define void @runtime_wait/,/^}/p' "$WORK_DIR/polls.out.ll" |
    grep -q 'HelixSynchronizer_stopThreads'; then
    fail "polls $pipeline: a function without the GC strategy reads the flag"
  fi
  if sed -n '/^define void @invoked/,/^}/p' "$WORK_DIR/polls.out.ll" |
    grep -q 'HelixSynchronizer_stopThreads'; then
    fail "polls $pipeline: an invoked poll reads the flag"
  fi
  cp "$WORK_DIR/polls.out.ll" "$WORK_DIR/polls.$(echo "$pipeline" | tr -dc 'O0-9').ll"
done
echo "PASS: polls_read_the_flag"

# ---------------------------------------------------------------------------
# Stack slots that follow the poll in the entry block stay in the entry block:
# behind the branch they would be allocated at run time and addressed through
# the frame pointer.
# ---------------------------------------------------------------------------
cat > "$WORK_DIR/slots.ll" << 'EOF'
declare void @scalanative_GC_yield() "helix-poll-flag"="HelixSynchronizer_stopThreads"
declare i64 @read(ptr)

define i64 @slots(ptr addrspace(1) %a, i64 %n) gc "statepoint-example" {
entry:
  call void @scalanative_GC_yield()
  %one = alloca i64, i64 1, align 8
  %many = alloca [16 x i64], align 8
  %sized = alloca i64, i64 %n, align 8
  store i64 42, ptr %one
  store i64 7, ptr %many
  store i64 9, ptr %sized
  %x = call i64 @read(ptr %one)
  %y = call i64 @read(ptr %many)
  %z = call i64 @read(ptr %sized)
  %v = load i64, ptr addrspace(1) %a
  %s0 = add i64 %x, %y
  %s1 = add i64 %s0, %z
  %s = add i64 %s1, %v
  ret i64 %s
}
EOF

for pipeline in 'default<O0>' 'default<O2>'; do
  rewrite slots "$pipeline"
  [ "$(flag_loads slots)" = 1 ] ||
    fail "slots $pipeline: the poll does not read the flag"
  # Fixed-size slots before the first branch, the one sized at run time after.
  LAYOUT=$(sed -n '/^define i64 @slots/,/^}/p' "$WORK_DIR/slots.out.ll" | awk '
    /^  br /               { branched = 1 }
    / = alloca i64, i64 %/ { if (branched) late_dyn++; else early_dyn++; next }
    / = alloca /           { if (branched) late++; else early++ }
    END { print early + 0, late + 0, early_dyn + 0, late_dyn + 0 }
  ')
  [ "$LAYOUT" = "2 0 0 1" ] ||
    fail "slots $pipeline: fixed slots before and after the branch, then sized ones, are '$LAYOUT', expected '2 0 0 1'"
done
echo "PASS: slots_stay_in_entry"

# ---------------------------------------------------------------------------
# Without the attribute, or when the name is taken by something else, polls
# stay calls.
# ---------------------------------------------------------------------------
sed 's/ "helix-poll-flag"="HelixSynchronizer_stopThreads"//' \
  "$WORK_DIR/polls.ll" > "$WORK_DIR/unnamed.ll"
rewrite unnamed 'default<O2>'
[ "$(flag_loads unnamed)" = 0 ] ||
  fail "unnamed: polls were inlined without a named flag"
if grep -q 'HelixSynchronizer_stopThreads' "$WORK_DIR/unnamed.out.ll"; then
  fail "unnamed: the flag was declared"
fi

{
  echo '@HelixSynchronizer_stopThreads = external global i32'
  cat "$WORK_DIR/polls.ll"
  echo 'define i32 @reads_other() {'
  echo '  %v = load i32, ptr @HelixSynchronizer_stopThreads'
  echo '  ret i32 %v'
  echo '}'
} > "$WORK_DIR/other_type.ll"
rewrite other_type 'default<O2>'
if grep -q 'load volatile' "$WORK_DIR/other_type.out.ll"; then
  fail "other_type: read a flag that is not a byte"
fi

sed 's/"helix-poll-flag"="HelixSynchronizer_stopThreads"/"helix-poll-flag"=""/' \
  "$WORK_DIR/polls.ll" > "$WORK_DIR/empty_name.ll"
rewrite empty_name 'default<O2>'
if grep -q 'load volatile' "$WORK_DIR/empty_name.out.ll"; then
  fail "empty_name: read a flag without a name"
fi

sed 's/"helix-poll-flag"="[A-Za-z_]*"/& "helix-poll-flag-bits"="24"/' \
  "$WORK_DIR/polls.ll" > "$WORK_DIR/odd_width.ll"
rewrite odd_width 'default<O2>'
if grep -q 'load volatile' "$WORK_DIR/odd_width.out.ll"; then
  fail "odd_width: read a flag of a width that is not supported"
fi
echo "PASS: polls_stay_calls"

# ---------------------------------------------------------------------------
# The declaration may give the width of the flag: a word is read as a word.
# ---------------------------------------------------------------------------
sed 's/"helix-poll-flag"="[A-Za-z_]*"/& "helix-poll-flag-bits"="32"/' \
  "$WORK_DIR/polls.ll" > "$WORK_DIR/word.ll"
for level in O0 O2; do
  rewrite word "default<$level>"
  LOADS=$(grep -c 'load volatile i32, ptr @HelixSynchronizer_stopThreads, align 4' \
    "$WORK_DIR/word.out.ll" || true)
  [ "$LOADS" = 5 ] ||
    fail "word $level: expected 5 loads of the flag, got $LOADS"
  cp "$WORK_DIR/word.out.ll" "$WORK_DIR/word.$level.ll"
done
echo "PASS: polls_read_a_word"

# ---------------------------------------------------------------------------
# Run it: no call while the flag is clear, one call per poll while it is set,
# and the same results either way.
# ---------------------------------------------------------------------------
cat > "$WORK_DIR/driver.c" << 'EOF'
#include <stdio.h>
#include <stdlib.h>

#ifndef FLAG
#define FLAG unsigned char
#define FLAG_SET 0x80
#endif
FLAG HelixSynchronizer_stopThreads;
static long yields;
static long steps;

void scalanative_GC_yield(void) { yields++; }
// Named by the module, never called: nothing here unwinds.
int __gxx_personality_v0(void) { return 0; }
void *step(void *p) {
    steps++;
    return p;
}

long sum_two(long *a, long *b);
long walk(long *a, long n);
long twice(long *a);

static int check(const char *what, long got, long want) {
    if (got == want) return 0;
    fprintf(stderr, "%s: got %ld, want %ld\n", what, got, want);
    return 1;
}

int main(void) {
    long a = 40, b = 2;
    int bad = 0;
    for (int set = 0; set <= 1; set++) {
        HelixSynchronizer_stopThreads = (FLAG)(set ? FLAG_SET : 0);
        yields = 0;
        steps = 0;
        bad |= check("sum_two", sum_two(&a, &b), 42);
        bad |= check("sum_two polls", yields, set ? 1 : 0);
        yields = 0;
        bad |= check("walk", walk(&a, 1000), 40);
        bad |= check("walk steps", steps, 1000);
        bad |= check("walk polls", yields, set ? 1001 : 0);
        yields = 0;
        bad |= check("twice", twice(&a), 80);
        bad |= check("twice polls", yields, set ? 2 : 0);
    }
    return bad;
}
EOF

for level in O0 O2; do
  "$CLANG" -O1 -Wno-override-module -no-pie -o "$WORK_DIR/run.$level" \
    "$WORK_DIR/polls.$level.ll" "$WORK_DIR/driver.c" 2> "$WORK_DIR/cc.$level.log" ||
    { cat "$WORK_DIR/cc.$level.log" >&2; fail "run $level: does not compile"; }
  "$WORK_DIR/run.$level" || fail "run $level: wrong result or poll count"
  # A bit that is not in the first byte of the word, whatever the byte order
  "$CLANG" -O1 -Wno-override-module -no-pie -DFLAG=unsigned -DFLAG_SET=0x100 \
    -o "$WORK_DIR/run.word.$level" "$WORK_DIR/word.$level.ll" \
    "$WORK_DIR/driver.c" 2> "$WORK_DIR/cc.$level.log" ||
    { cat "$WORK_DIR/cc.$level.log" >&2; fail "run word $level: does not compile"; }
  "$WORK_DIR/run.word.$level" ||
    fail "run word $level: wrong result or poll count"
done
echo "PASS: polls_run"

echo "ALL PASS"

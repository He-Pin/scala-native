#!/usr/bin/env sh
# SPDX-License-Identifier: Apache-2.0
#
# Copyright 2026 Scala Native Contributors
#
# Null checks without instructions (HelixImplicitNull.h): the plugin marks the
# tests that throw a NullPointerException and no others, the code generator
# removes the marked tests that it can, and implicitNullChecks.c continues at
# the code that throws. The last step runs on the host, in both the frame of
# the access and a caller that catches nothing.
set -eu

SCRIPT_DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
RUNTIME_DIR="$SCRIPT_DIR/../../nativelib/src/main/resources/scala-native"
LLVM_BIN="${LLVM_BIN:-/usr/lib/llvm-16/bin}"
LLVM_MAJOR="${LLVM_MAJOR:-16}"
OPT="$LLVM_BIN/opt"
LLC="$LLVM_BIN/llc"

if [ ! -x "$OPT" ]; then
  echo "error: $OPT not found" >&2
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

fail() {
  echo "FAIL: $1" >&2
  exit 1
}

cat > "$WORK_DIR/null.ll" <<'LL'
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"

declare void @"_SM34scala.scalanative.runtime.package$D16throwNullPointernEO"(ptr)
declare void @other()

; A field near the reference.
define i64 @field(ptr addrspace(1) %ref) gc "statepoint-example" {
entry:
  %null = icmp eq ptr addrspace(1) %ref, null
  br i1 %null, label %npe, label %some
some:
  %at = getelementptr i8, ptr addrspace(1) %ref, i64 24
  %v = load i64, ptr addrspace(1) %at, align 8
  ret i64 %v
npe:
  call void @"_SM34scala.scalanative.runtime.package$D16throwNullPointernEO"(ptr null)
  unreachable
}

; The other way around, a store, and one more jump before the exception.
define void @put(ptr addrspace(1) %ref, i64 %v) gc "statepoint-example" {
entry:
  %some.c = icmp ne ptr addrspace(1) %ref, null
  br i1 %some.c, label %some, label %cold
some:
  %at = getelementptr i8, ptr addrspace(1) %ref, i64 16
  store i64 %v, ptr addrspace(1) %at, align 8
  ret void
cold:
  br label %npe
npe:
  call void @"_SM34scala.scalanative.runtime.package$D16throwNullPointernEO"(ptr null)
  unreachable
}

; Just below the reference, thus not on the page at address 0.
define i64 @before(ptr addrspace(1) %ref) gc "statepoint-example" {
entry:
  %null = icmp eq ptr addrspace(1) %ref, null
  br i1 %null, label %npe, label %some
some:
  %at = getelementptr i8, ptr addrspace(1) %ref, i64 -8
  %v = load i64, ptr addrspace(1) %at, align 8
  ret i64 %v
npe:
  call void @"_SM34scala.scalanative.runtime.package$D16throwNullPointernEO"(ptr null)
  unreachable
}

; Too far from address 0 for the fault to be certain.
define i64 @far(ptr addrspace(1) %ref) gc "statepoint-example" {
entry:
  %null = icmp eq ptr addrspace(1) %ref, null
  br i1 %null, label %npe, label %some
some:
  %at = getelementptr i8, ptr addrspace(1) %ref, i64 1048576
  %v = load i64, ptr addrspace(1) %at, align 8
  ret i64 %v
npe:
  call void @"_SM34scala.scalanative.runtime.package$D16throwNullPointernEO"(ptr null)
  unreachable
}

; A test that the program makes itself.
define i64 @orElse(ptr addrspace(1) %ref) gc "statepoint-example" {
entry:
  %null = icmp eq ptr addrspace(1) %ref, null
  br i1 %null, label %none, label %some
some:
  %at = getelementptr i8, ptr addrspace(1) %ref, i64 24
  %v = load i64, ptr addrspace(1) %at, align 8
  ret i64 %v
none:
  call void @other()
  ret i64 -1
}

; No reference is compared.
define i64 @index(i64 %i, i64 %n, ptr %p) gc "statepoint-example" {
entry:
  %in = icmp ne i64 %i, 0
  br i1 %in, label %some, label %npe
some:
  %v = load i64, ptr %p, align 8
  ret i64 %v
npe:
  call void @"_SM34scala.scalanative.runtime.package$D16throwNullPointernEO"(ptr null)
  unreachable
}
LL

# A second module: each has a list of its own, and the linker joins them.
sed 's/@field(/@field2(/; s/@put(/@put2(/; s/@before(/@before2(/; s/@far(/@far2(/;
  s/@orElse(/@orElse2(/; s/@index(/@index2(/; s/i64 24$/i64 40/' \
  "$WORK_DIR/null.ll" > "$WORK_DIR/two.ll"
# And one where no test can be removed, so LLVM writes no list.
sed -n '/^target/p; /^declare/p; /^define .*@far(/,/^}/p' "$WORK_DIR/null.ll" |
  sed 's/@far(/@far3(/' > "$WORK_DIR/none.ll"
for m in null two none; do
  "$OPT" -load-pass-plugin="$PLUGIN" -passes='default<O2>' -S \
    -enable-implicit-null-checks "$WORK_DIR/$m.ll" -o "$WORK_DIR/$m.out.ll"
  "$OPT" -passes=verify -disable-output "$WORK_DIR/$m.out.ll"
  grep -q 'scalanative_faultmaps' "$WORK_DIR/$m.out.ll" ||
    fail "$m: the module does not say where its fault maps are"
done
"$OPT" -load-pass-plugin="$PLUGIN" -passes='default<O2>' -S \
  "$WORK_DIR/null.ll" -o "$WORK_DIR/plain.out.ll"
! grep -q 'scalanative_faultmaps' "$WORK_DIR/plain.out.ll" ||
  fail "the module looks for fault maps that LLVM does not write"

# The body of one function in the IR.
body() {
  sed -n "/^define .*@$1(/,/^}/p" "$WORK_DIR/null.out.ll"
}
for fn in field put far; do
  body $fn | grep -q 'make\.implicit' || fail "$fn: the check is not marked"
done
for fn in before orElse index; do
  ! body $fn | grep -q 'make\.implicit' || fail "$fn: marked"
done

# Code for both targets. The number of accesses in the fault maps says how many
# tests were removed; an access that stands for a test faults on its own.
faults_of() { grep -c "faulting\|on-fault" "$1" || true; }
for triple in x86_64-unknown-linux-gnu aarch64-unknown-linux-gnu; do
  asm="$WORK_DIR/$triple.s"
  if ! "$LLC" -mtriple=$triple -O2 -enable-implicit-null-checks \
    "$WORK_DIR/null.out.ll" -o "$asm" 2> "$WORK_DIR/llc.err"; then
    # A build of LLVM may leave a target out.
    grep -q "unable to get target\|No available targets\|no target" \
      "$WORK_DIR/llc.err" || { cat "$WORK_DIR/llc.err" >&2; fail "$triple"; }
    continue
  fi
  [ "$(faults_of "$asm")" = 2 ] ||
    fail "$triple: $(faults_of "$asm") tests removed, expected 2"
  grep -q '__LLVM_FaultMaps' "$asm" || fail "$triple: no fault maps"
  "$LLC" -mtriple=$triple -O2 "$WORK_DIR/plain.out.ll" -o "$asm"
  ! grep -q 'llvm_faultmaps' "$asm" || fail "$triple: fault maps without option"
done

# From the fault to the exception, on this machine.
case "$(uname -s)-$(uname -m)" in
  Linux-x86_64 | Linux-aarch64) ;;
  *)
    echo "ok: implicit null checks (not run on this host)"
    exit 0
    ;;
esac

cat > "$WORK_DIR/main.c" <<'C'
#include "implicitNullChecks.h"
#include <setjmp.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <ucontext.h>

long field(void *);
void put(void *, long);
long before(void *);
long far(void *);
long field2(void *);
void put2(void *, long);
long far3(void *);

static sigjmp_buf catcher;
static volatile int faults, passedOn;
static siginfo_t nullInfo;
static ucontext_t nullContext;

void npe(void *) __asm__(
    "_SM34scala.scalanative.runtime.package$D16throwNullPointernEO");
void npe(void *unused) {
    (void)unused;
    longjmp(catcher, 1);
}
void other(void) {}

static void handler(int sig, siginfo_t *info, void *context) {
    if (++faults == 1) {
        nullInfo = *info;
        nullContext = *(ucontext_t *)context;
    }
    if (scalanative_ImplicitNullChecks_handle(info, context))
        return;
    passedOn++;
    siglongjmp(catcher, 2);
}

#define CHECK(c)                                                               \
    if (!(c)) {                                                                \
        fprintf(stderr, "FAIL: %s, line %d\n", #c, __LINE__);                  \
        return 1;                                                              \
    }

int main(void) {
    long object[8] = {0, 1, 2, 3, 4, 5, 6, 7};
    struct sigaction action;
    memset(&action, 0, sizeof(action));
    action.sa_sigaction = handler;
    action.sa_flags = SA_SIGINFO;
    sigaction(SIGSEGV, &action, NULL);
    scalanative_ImplicitNullChecks_init();

    CHECK(field(object) == 3);
    put(object, 42);
    CHECK(object[2] == 42);
    CHECK(faults == 0);

    // More than once: the signal has to be unblocked again.
    for (volatile int i = 0; i < 3; i++) {
        int how = sigsetjmp(catcher, 0);
        if (how == 0)
            field(NULL);
        CHECK(how == 1 && faults == i + 1);
    }
    volatile int how = sigsetjmp(catcher, 0);
    if (how == 0) {
        put(NULL, 1);
    } else {
        CHECK(faults == 4);
    }
    // Another module.
    CHECK(field2(object) == 5);
    how = sigsetjmp(catcher, 0);
    if (how == 0)
        field2(NULL);
    CHECK(how == 1 && faults == 5);
    how = sigsetjmp(catcher, 0);
    if (how == 0)
        put2(NULL, 1);
    CHECK(how == 1 && faults == 6);
    faults = 4;
    // These still have their test.
    how = sigsetjmp(catcher, 0);
    if (how == 0)
        far(NULL);
    CHECK(faults == 4 && passedOn == 0);
    how = sigsetjmp(catcher, 0);
    if (how == 0)
        far3(NULL);
    CHECK(faults == 4 && passedOn == 0);
    CHECK(before(object + 5) == 4);
    how = sigsetjmp(catcher, 0);
    if (how == 0)
        before(NULL);
    CHECK(faults == 4 && passedOn == 0);
    // Which addresses count as null, for an access that is listed.
    ucontext_t context = nullContext;
    siginfo_t info = nullInfo;
    CHECK(scalanative_ImplicitNullChecks_handle(&info, &context));
    info.si_addr = (void *)-8L;
    context = nullContext;
    CHECK(scalanative_ImplicitNullChecks_handle(&info, &context));
    info.si_addr = (void *)4096L;
    context = nullContext;
    CHECK(!scalanative_ImplicitNullChecks_handle(&info, &context));
    // Any other access is a fault like before.
    if (sigsetjmp(catcher, 1) == 0)
        (void)*(volatile long *)8;
    CHECK(faults == 5 && passedOn == 1);
    // As is a fault of such an access at another address.
    if (sigsetjmp(catcher, 1) == 0)
        field((void *)0x7000);
    CHECK(faults == 6 && passedOn == 2);
    // A signal that a process sends is not a fault.
    if (sigsetjmp(catcher, 1) == 0)
        raise(SIGSEGV);
    CHECK(faults == 7 && passedOn == 3);
#ifdef __x86_64__
    // No address at all: the processor reports it without one, which must not
    // pass for address 0.
    if (sigsetjmp(catcher, 1) == 0)
        field((void *)0x8000000000000000UL);
    CHECK(faults == 8 && passedOn == 4);
#endif
    return 0;
}
C
CLANG="$LLVM_BIN/clang"
for m in null two none; do
  "$CLANG" -O2 -mllvm -enable-implicit-null-checks -w \
    -c "$WORK_DIR/$m.out.ll" -o "$WORK_DIR/$m.o"
done
"$CLANG" -O1 -Wall -Wextra -DSCALANATIVE_IMPLICIT_NULL_CHECKS \
  -I"$RUNTIME_DIR" -c "$WORK_DIR/main.c" -o "$WORK_DIR/main.o"
"$CLANG" -O2 -Wall -Wextra -DSCALANATIVE_IMPLICIT_NULL_CHECKS \
  -c "$RUNTIME_DIR/implicitNullChecks.c" -o "$WORK_DIR/runtime.o"
link() {
  out=$1
  shift
  "$CLANG" "$WORK_DIR/null.o" "$WORK_DIR/none.o" "$WORK_DIR/main.o" \
    "$WORK_DIR/runtime.o" "$WORK_DIR/two.o" "$@" -o "$WORK_DIR/$out"
}
link main -no-pie
"$WORK_DIR/main" || fail "the program that throws"

# Nothing depends on the file of the program, nor on how it was started.
if command -v strip > /dev/null 2>&1; then
  strip "$WORK_DIR/main"
  "$WORK_DIR/main" || fail "stripped"
fi
for loader in /lib64/ld-linux-x86-64.so.2 /lib/ld-linux-aarch64.so.1; do
  [ ! -x $loader ] || $loader "$WORK_DIR/main" || fail "started by $loader"
done
# A linker that removes what nothing refers to keeps both sections.
link gc -no-pie -Wl,--gc-sections
"$WORK_DIR/gc" || fail "with --gc-sections"
# The module without a list is the last.
"$CLANG" "$WORK_DIR/null.o" "$WORK_DIR/main.o" "$WORK_DIR/runtime.o" \
  "$WORK_DIR/two.o" "$WORK_DIR/none.o" -no-pie -o "$WORK_DIR/last"
"$WORK_DIR/last" || fail "with an empty list at the end"
# A program without any.
printf '%s\n' '#include "implicitNullChecks.h"' '#include <string.h>' \
  'int main(void) { siginfo_t i; ucontext_t c; memset(&i, 0, sizeof(i));' \
  'memset(&c, 0, sizeof(c)); i.si_code = SEGV_MAPERR;' \
  'return scalanative_ImplicitNullChecks_handle(&i, &c); }' \
  > "$WORK_DIR/empty.c"
"$CLANG" -D_GNU_SOURCE -DSCALANATIVE_IMPLICIT_NULL_CHECKS -I"$RUNTIME_DIR" \
  "$WORK_DIR/empty.c" "$WORK_DIR/runtime.o" -no-pie -o "$WORK_DIR/empty"
"$WORK_DIR/empty" || fail "a program without fault maps"
echo "ok: implicit null checks"

#!/usr/bin/env bash
# Formal verification gate for Helix concurrent Young GC vs Old Group Phase 4:
#   1. Isolated toolchain checks (Apalache 0.63.0 + Java 21+, Lean 4.19.0).
#   2. Apalache 0.63.0 symbolic check of HelixConcurrentGC.tla/.cfg.
#   3. Lean 4.19.0 core-only compilation of HelixConcurrentGC.lean (zero sorry).
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
TARGET="$ROOT/target/Debug"
TOOLS="$TARGET/formal-tools"
FORMAL="$ROOT/nativelib/src/test/formal/helix"
TLA="$FORMAL/HelixConcurrentGC.tla"
CFG="$FORMAL/HelixConcurrentGC.cfg"
LEAN_FILE="$FORMAL/HelixConcurrentGC.lean"

die() {
    echo "ERROR: $*" >&2
    exit 1
}

first_line() {
    tr -d '\r' | sed -n '1p'
}

echo "== Helix formal verification gate =="
echo "root: $ROOT"

# ---------------------------------------------------------------------------
# 1. Toolchain isolation, versions and SHA-256 verification.
# ---------------------------------------------------------------------------
if ! command -v java >/dev/null 2>&1; then
    die "java not found (Apalache 0.63.0 requires Java 21+)"
fi
JAVA_OUT="$(java -version 2>&1)"
JAVA_VERSION_LINE="${JAVA_OUT%%$'\n'*}"
if [[ "$JAVA_OUT" =~ version[[:space:]]+\"([^\"]+)\" ]]; then
    JAVA_VERSION="${BASH_REMATCH[1]}"
else
    die "cannot parse Java version: $JAVA_VERSION_LINE"
fi
JAVA_MAJOR="${JAVA_VERSION%%.*}"
case "$JAVA_MAJOR" in
'' | *[!0-9]*) die "cannot parse Java version: $JAVA_VERSION_LINE" ;;
esac
if [ "$JAVA_MAJOR" -lt 21 ]; then
    die "Java >= 21 required by Apalache 0.63.0, found $JAVA_VERSION"
fi
echo "java: $JAVA_VERSION_LINE (major $JAVA_MAJOR >= 21 OK)"

DEFAULT_APALACHE="$TOOLS/apalache-extract/apalache-0.63.0/bin/apalache-mc"
APALACHE_BIN="${APALACHE_BIN:-$DEFAULT_APALACHE}"
if [ ! -x "$APALACHE_BIN" ]; then
    APALACHE_BIN="$(find "$TOOLS/apalache-extract" -type f -name apalache-mc \
        -perm -111 2>/dev/null | sort | sed -n '1p' || true)"
fi
[ -n "$APALACHE_BIN" ] && [ -x "$APALACHE_BIN" ] ||
    die "Apalache 0.63.0 not found under $TOOLS/apalache-extract (set APALACHE_BIN)"
APALACHE_VERSION_LINE="$("$APALACHE_BIN" version 2>&1 | first_line)"
case "$APALACHE_VERSION_LINE" in
*0.63.0*) ;;
*) die "expected Apalache 0.63.0, got: $APALACHE_VERSION_LINE" ;;
esac
echo "apalache: $APALACHE_VERSION_LINE ($APALACHE_BIN)"

OS_NAME="$(uname -s)"
ARCH_NAME="$(uname -m)"
case "${OS_NAME}_${ARCH_NAME}" in
Darwin_arm64 | Darwin_aarch64)
    LEAN_PLATFORM="darwin_aarch64"
    LEAN_DEFAULT_SHA256="94d4246fd90a152a4819419498d3e45c941a31638a57a0a8e32561494ab6cea7"
    ;;
Darwin_x86_64)
    LEAN_PLATFORM="darwin"
    LEAN_DEFAULT_SHA256=""
    ;;
Linux_x86_64 | Linux_amd64)
    LEAN_PLATFORM="linux"
    LEAN_DEFAULT_SHA256=""
    ;;
Linux_aarch64 | Linux_arm64)
    LEAN_PLATFORM="linux_aarch64"
    LEAN_DEFAULT_SHA256=""
    ;;
*)
    die "unsupported platform for Lean 4.19.0: ${OS_NAME}_${ARCH_NAME}"
    ;;
esac
LEAN_ARCHIVE="lean-4.19.0-${LEAN_PLATFORM}.tar.zst"
DEFAULT_LEAN="$TOOLS/lean-extract/lean-4.19.0-${LEAN_PLATFORM}/bin/lean"
LEAN_BIN="${LEAN_BIN:-$DEFAULT_LEAN}"
if [ ! -x "$LEAN_BIN" ]; then
    LEAN_BIN="$(find "$TOOLS/lean-extract" -type f -name lean \
        -perm -111 2>/dev/null | sort | sed -n '1p' || true)"
fi
[ -n "$LEAN_BIN" ] && [ -x "$LEAN_BIN" ] ||
    die "Lean 4.19.0 ($LEAN_PLATFORM) not found under $TOOLS/lean-extract (set LEAN_BIN)"
LEAN_VERSION_LINE="$("$LEAN_BIN" --version 2>&1 | first_line)"
case "$LEAN_VERSION_LINE" in
*"version 4.19.0"*) ;;
*) die "expected Lean 4.19.0, got: $LEAN_VERSION_LINE" ;;
esac
echo "lean: $LEAN_VERSION_LINE ($LEAN_BIN, platform=$LEAN_PLATFORM)"

sha256_file() {
    if command -v sha256sum >/dev/null 2>&1; then
        sha256sum "$1" | awk '{print $1}'
    else
        shasum -a 256 "$1" | awk '{print $1}'
    fi
}

check_sha256() {
    local file="$1" expected="$2" label="$3"
    if [ ! -f "$file" ]; then
        echo "WARN: $label archive not found at $file (skipping archive SHA-256)"
        return 0
    fi
    if [ -z "$expected" ]; then
        echo "WARN: no pinned SHA-256 for $label (set LEAN_ARCHIVE_SHA256 to verify)"
        return 0
    fi
    local actual
    actual="$(sha256_file "$file")"
    if [ "$actual" != "$expected" ]; then
        die "$label SHA-256 mismatch: expected $expected, got $actual"
    fi
    echo "sha256: $label $actual OK ($file)"
}

check_sha256 "$TOOLS/apalache-download/apalache-0.63.0.tgz" \
    "a756e96af249bf33cd7629667a49472cb26ac8227c48583da139b414834d59df" \
    "apalache-0.63.0.tgz"
check_sha256 "$TOOLS/lean-download/$LEAN_ARCHIVE" \
    "${LEAN_ARCHIVE_SHA256:-$LEAN_DEFAULT_SHA256}" \
    "$LEAN_ARCHIVE"

RUN_ID="formal-$(date +%Y%m%d-%H%M%S)-$$"
RUN_DIR="$TARGET/helix-formal/$RUN_ID"
mkdir -p "$RUN_DIR/apalache-out"
echo "run-dir: $RUN_DIR"

# ---------------------------------------------------------------------------
# 2. Apalache symbolic model checking (Snowcat type annotations + full Inv).
# ---------------------------------------------------------------------------
echo "== Apalache 0.63.0 check (length 7) =="
APALACHE_LOG="$RUN_DIR/apalache-check.log"
"$APALACHE_BIN" check \
    --config="$CFG" \
    --length=7 \
    --out-dir="$RUN_DIR/apalache-out" \
    "$TLA" 2>&1 | tee "$APALACHE_LOG"
grep -q "EXITCODE: OK" "$APALACHE_LOG" ||
    die "Apalache did not report EXITCODE: OK"
grep -q "NoError" "$APALACHE_LOG" ||
    die "Apalache did not report NoError for Inv1..Inv5"

# ---------------------------------------------------------------------------
# 3. Lean 4.19.0 core-only compilation (no Mathlib / Lake dependencies).
# ---------------------------------------------------------------------------
echo "== Lean 4.19.0 proof compile (zero sorry/admit) =="
[ -f "$LEAN_FILE" ] || die "missing Lean proof: $LEAN_FILE"
if grep -nE '^[[:space:]]*(import|require)[[:space:]]+(Mathlib|lake)' \
    "$LEAN_FILE" >/dev/null 2>&1; then
    die "Lean proof must not import Mathlib or external Lake dependencies"
fi
if grep -nE '\b(sorry|admit)\b' "$LEAN_FILE"; then
    die "Lean proof contains forbidden sorry/admit"
fi
LEAN_LOG="$RUN_DIR/lean-compile.log"
"$LEAN_BIN" "$LEAN_FILE" 2>&1 | tee "$LEAN_LOG"

echo "== FORMAL CHECK PASSED (Apalache length 7 + Lean 4.19.0 zero sorry) =="

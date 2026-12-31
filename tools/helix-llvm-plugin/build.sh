#!/bin/sh
# SPDX-License-Identifier: Apache-2.0
#
# Copyright 2026 Scala Native Contributors
#
# Self-contained builder for Helix LLVM pass plugins (LLVM 16-23, Linux/macOS),
# and of the program that takes their place where clang loads no plugin (Windows;
# run it with the sh of Git for Windows).
# Outputs built library path(s) to stdout (one per line); logs go to stderr.
set -eu

SCRIPT_DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)

TARGET="all"
REQ_LLVM_MAJOR=""
CACHE_ROOT="${XDG_CACHE_HOME:-${HOME:-/tmp}/.cache}/scala-native/helix-llvm-plugin"

usage() {
  cat >&2 <<'EOF'
Usage: build.sh [--target statepoint|optimizer|all|program] [--llvm-major N] [--cache-dir DIR]

Environment variables:
  LLVM_CONFIG     Explicit path to llvm-config binary
  CXX             Explicit path to C++ compiler
  XDG_CACHE_HOME  Override base cache directory (default: ~/.cache)
EOF
}

while [ $# -gt 0 ]; do
  case "$1" in
    --target)
      [ $# -ge 2 ] || { echo "helix-llvm-plugin: --target requires an argument" >&2; exit 2; }
      TARGET="$2"
      shift 2
      ;;
    --llvm-major)
      [ $# -ge 2 ] || { echo "helix-llvm-plugin: --llvm-major requires an argument" >&2; exit 2; }
      REQ_LLVM_MAJOR="$2"
      shift 2
      ;;
    --cache-dir)
      [ $# -ge 2 ] || { echo "helix-llvm-plugin: --cache-dir requires an argument" >&2; exit 2; }
      CACHE_ROOT="$2"
      shift 2
      ;;
    -h|--help)
      usage
      exit 0
      ;;
    *)
      echo "helix-llvm-plugin: unknown argument: $1" >&2
      usage
      exit 2
      ;;
  esac
done

case "$TARGET" in
  statepoint|optimizer|all|program) ;;
  *)
    echo "helix-llvm-plugin: invalid --target '$TARGET' (expected statepoint, optimizer, all, or program)" >&2
    exit 2
    ;;
esac

detect_llvm_config() {
  if [ -n "${LLVM_CONFIG:-}" ]; then
    if command -v "$LLVM_CONFIG" >/dev/null 2>&1; then
      echo "$LLVM_CONFIG"
      return 0
    fi
    echo "helix-llvm-plugin: LLVM_CONFIG='$LLVM_CONFIG' is not executable" >&2
    return 1
  fi

  if [ -n "$REQ_LLVM_MAJOR" ]; then
    for cand in \
      "llvm-config-${REQ_LLVM_MAJOR}" \
      "/usr/lib/llvm-${REQ_LLVM_MAJOR}/bin/llvm-config" \
      "/opt/homebrew/opt/llvm@${REQ_LLVM_MAJOR}/bin/llvm-config" \
      "/usr/local/opt/llvm@${REQ_LLVM_MAJOR}/bin/llvm-config"; do
      if command -v "$cand" >/dev/null 2>&1; then
        echo "$cand"
        return 0
      fi
    done
    # Fallback to plain llvm-config only if its major version matches.
    if command -v llvm-config >/dev/null 2>&1; then
      v=$(llvm-config --version 2>/dev/null || true)
      maj=$(printf '%s' "$v" | cut -d. -f1)
      if [ "$maj" = "$REQ_LLVM_MAJOR" ]; then
        echo "llvm-config"
        return 0
      fi
    fi
    echo "helix-llvm-plugin: could not find llvm-config for LLVM ${REQ_LLVM_MAJOR}." >&2
    echo "  Install LLVM ${REQ_LLVM_MAJOR} dev headers (e.g. apt install llvm-${REQ_LLVM_MAJOR}-dev or brew install llvm@${REQ_LLVM_MAJOR}) or set LLVM_CONFIG." >&2
    return 1
  fi

  for cand in \
    llvm-config \
    llvm-config-23 llvm-config-22 llvm-config-21 llvm-config-20 llvm-config-19 \
    llvm-config-18 llvm-config-17 llvm-config-16 \
    /opt/homebrew/opt/llvm/bin/llvm-config \
    /usr/local/opt/llvm/bin/llvm-config; do
    if command -v "$cand" >/dev/null 2>&1; then
      echo "$cand"
      return 0
    fi
  done

  echo "helix-llvm-plugin: llvm-config not found (supported LLVM versions: 16-23)." >&2
  echo "  Install LLVM dev headers (e.g. apt install llvm-16-dev or brew install llvm) or set LLVM_CONFIG." >&2
  return 1
}

LLVM_CFG=$(detect_llvm_config)

# llvm-config.exe ends its lines with CR LF and writes paths with backslashes.
llvm_config() {
  "$LLVM_CFG" "$@" | tr -d '\r' | tr '\\' '/'
}

LLVM_VERSION=$(llvm_config --version)
LLVM_MAJOR=$(printf '%s' "$LLVM_VERSION" | cut -d. -f1)

case "$LLVM_MAJOR" in
  16|17|18|19|20|21|22|23) ;;
  *)
    echo "helix-llvm-plugin: unsupported LLVM version '$LLVM_VERSION' from '$LLVM_CFG' (expected LLVM 16-23)." >&2
    exit 1
    ;;
esac

if [ -n "$REQ_LLVM_MAJOR" ] && [ "$LLVM_MAJOR" != "$REQ_LLVM_MAJOR" ]; then
  echo "helix-llvm-plugin: LLVM version mismatch: requested LLVM ${REQ_LLVM_MAJOR}, but '$LLVM_CFG' is LLVM ${LLVM_VERSION}." >&2
  exit 1
fi

LLVM_INCLUDEDIR=$(llvm_config --includedir)
# LLVM 22 moved the plugin interface from Passes to Plugins.
if [ ! -f "$LLVM_INCLUDEDIR/llvm/Plugins/PassPlugin.h" ] &&
   [ ! -f "$LLVM_INCLUDEDIR/llvm/Passes/PassPlugin.h" ]; then
  echo "helix-llvm-plugin: missing LLVM header 'llvm/Passes/PassPlugin.h' or 'llvm/Plugins/PassPlugin.h' in '$LLVM_INCLUDEDIR'." >&2
  echo "  Install LLVM ${LLVM_MAJOR} development headers (e.g. apt install llvm-${LLVM_MAJOR}-dev or brew install llvm@${LLVM_MAJOR})." >&2
  exit 1
fi

detect_cxx() {
  if [ -n "${CXX:-}" ]; then
    if command -v "$CXX" >/dev/null 2>&1; then
      echo "$CXX"
      return 0
    fi
    echo "helix-llvm-plugin: CXX='$CXX' is not executable" >&2
    return 1
  fi

  llvm_bin_dir=$(llvm_config --bindir 2>/dev/null || true)
  if [ -n "$llvm_bin_dir" ] && [ -x "$llvm_bin_dir/clang++" ]; then
    echo "$llvm_bin_dir/clang++"
    return 0
  fi

  for cand in "clang++-${LLVM_MAJOR}" clang++ c++ g++; do
    if command -v "$cand" >/dev/null 2>&1; then
      echo "$cand"
      return 0
    fi
  done

  echo "helix-llvm-plugin: no C++ compiler found (set CXX)." >&2
  return 1
}

CXX_BIN=$(detect_cxx)

UNAME_S=$(uname -s)
UNAME_M=$(uname -m)
case "$UNAME_S" in
  Darwin*)
    EXT="dylib"
    LINK_FLAGS="-shared -undefined dynamic_lookup"
    ;;
  *)
    EXT="so"
    LINK_FLAGS="-shared"
    ;;
esac

sha256_file() {
  if command -v sha256sum >/dev/null 2>&1; then
    sha256sum "$1" | awk '{print $1}'
  elif command -v shasum >/dev/null 2>&1; then
    shasum -a 256 "$1" | awk '{print $1}'
  elif command -v openssl >/dev/null 2>&1; then
    openssl dgst -sha256 "$1" | awk '{print $NF}'
  else
    echo "helix-llvm-plugin: no SHA-256 tool found (need sha256sum, shasum, or openssl)." >&2
    exit 1
  fi
}

sha256_stdin() {
  if command -v sha256sum >/dev/null 2>&1; then
    sha256sum | awk '{print $1}'
  elif command -v shasum >/dev/null 2>&1; then
    shasum -a 256 | awk '{print $1}'
  elif command -v openssl >/dev/null 2>&1; then
    openssl dgst -sha256 | awk '{print $NF}'
  else
    echo "helix-llvm-plugin: no SHA-256 tool found (need sha256sum, shasum, or openssl)." >&2
    exit 1
  fi
}

case "$(llvm_config --host-target 2>/dev/null || true)" in
  *msvc*)
    case "$LLVM_INCLUDEDIR" in
      *" "*)
        echo "helix-llvm-plugin: '$LLVM_INCLUDEDIR' contains a space. Move LLVM to a directory without one." >&2
        exit 1
        ;;
    esac
    # llvm-config names the options of cl.exe, and clang++ is used here.
    # The shell would take -IC:/ for a list of paths and rewrite it.
    LLVM_CXXFLAGS="-I $LLVM_INCLUDEDIR -fno-rtti -D_HAS_EXCEPTIONS=0 -D_CRT_SECURE_NO_WARNINGS"
    BASE_CXXFLAGS="-O2"
    ;;
  *)
    LLVM_CXXFLAGS=$(llvm_config --cxxflags)
    BASE_CXXFLAGS="-O2 -fPIC"
    ;;
esac
OVERRIDE_CXXFLAGS="-std=c++17 -fno-exceptions"
SCRIPT_HASH=$(sha256_file "$SCRIPT_DIR/build.sh")
SHARED_HEADERS="HelixAddressBits.h HelixAllocInline.h HelixBarrierLoops.h HelixChunkLatch.h HelixDecodeFold.h HelixFreshObjects.h HelixImplicitNull.h HelixLlvmCompat.h HelixNativeEntry.h HelixPins.h HelixRangeChecks.h HelixRootCheck.h HelixSlotRoots.h HelixStackMapPrinter.h HelixStackSlots.h"
for header in $SHARED_HEADERS; do
  if [ ! -f "$SCRIPT_DIR/$header" ]; then
    echo "helix-llvm-plugin: source file not found: $SCRIPT_DIR/$header" >&2
    exit 1
  fi
done

is_cache_valid() {
  _out="$1"
  _stamp="$2"
  _expected="$3"
  if [ -f "$_out" ] && [ -f "$_stamp" ]; then
    _recorded=$(cat "$_stamp" 2>/dev/null || true)
    [ "$_recorded" = "$_expected" ]
    return $?
  fi
  return 1
}

LOCK_DIR=""
TMP_OUT=""
TMP_STAMP=""

cleanup_lock_and_tmps() {
  if [ -n "$TMP_OUT" ]; then rm -f "$TMP_OUT"; fi
  if [ -n "$TMP_STAMP" ]; then rm -f "$TMP_STAMP"; fi
  if [ -n "$LOCK_DIR" ]; then rmdir "$LOCK_DIR" 2>/dev/null || true; fi
  TMP_OUT=""
  TMP_STAMP=""
  LOCK_DIR=""
}

# The callers on Windows are native programs, unlike this shell.
print_path() {
  if command -v cygpath >/dev/null 2>&1; then
    cygpath -m "$1"
  else
    printf '%s\n' "$1"
  fi
}

# build_one SOURCE OUTPUT DEPENDENCIES LINK_FLAGS LIBRARIES
build_one() {
  plugin_name="$1"
  output_name="$2"
  dependencies="$3"
  link_flags="$4"
  libraries="$5"
  src_file="$SCRIPT_DIR/${plugin_name}.cpp"
  if [ ! -f "$src_file" ]; then
    echo "helix-llvm-plugin: source file not found: $src_file" >&2
    exit 1
  fi

  # The files that the source includes count as part of it.
  # shellcheck disable=SC2086
  src_hash=$(cd "$SCRIPT_DIR" && cat "$src_file" $dependencies | sha256_stdin)
  expected_stamp="${LLVM_VERSION}:${src_hash}"
  key=$(printf '%s\n' "$LLVM_VERSION" "$UNAME_S" "$UNAME_M" "$CXX_BIN" "$BASE_CXXFLAGS" "$LLVM_CXXFLAGS" "$OVERRIDE_CXXFLAGS" "$link_flags $libraries" "$SCRIPT_HASH" "$src_hash" | sha256_stdin | cut -c1-12)
  cache_dir="${CACHE_ROOT}/llvm-${LLVM_MAJOR}-${key}"
  out_file="${cache_dir}/${output_name}"
  stamp_file="${out_file}.sha256"

  # Fast lock-free cache check.
  if is_cache_valid "$out_file" "$stamp_file" "$expected_stamp"; then
    echo "helix-llvm-plugin: cache hit for ${plugin_name} (${out_file})" >&2
    print_path "$out_file"
    return 0
  fi

  mkdir -p "$cache_dir"
  lock_dir="${out_file}.lock"
  waited=0
  while ! mkdir "$lock_dir" 2>/dev/null; do
    waited=$((waited + 1))
    if [ "$waited" -ge 300 ]; then
      echo "helix-llvm-plugin: timed out waiting for build lock '$lock_dir'" >&2
      exit 1
    fi
    sleep 0.2 2>/dev/null || sleep 1
  done

  LOCK_DIR="$lock_dir"
  TMP_OUT="${out_file}.tmp.$$"
  TMP_STAMP="${stamp_file}.tmp.$$"
  trap 'cleanup_lock_and_tmps' EXIT INT TERM HUP

  # Re-check after acquiring lock in case another process completed the build.
  if is_cache_valid "$out_file" "$stamp_file" "$expected_stamp"; then
    cleanup_lock_and_tmps
    trap - EXIT INT TERM HUP
    echo "helix-llvm-plugin: cache hit for ${plugin_name} (${out_file})" >&2
    print_path "$out_file"
    return 0
  fi

  echo "helix-llvm-plugin: building ${plugin_name} with LLVM ${LLVM_VERSION} (${CXX_BIN})..." >&2
  # Word-splitting is intentional for BASE_CXXFLAGS / LLVM_CXXFLAGS / OVERRIDE_CXXFLAGS / link_flags / libraries.
  # shellcheck disable=SC2086
  if ! "$CXX_BIN" $BASE_CXXFLAGS $LLVM_CXXFLAGS $OVERRIDE_CXXFLAGS $link_flags "$src_file" -o "$TMP_OUT" $libraries; then
    cleanup_lock_and_tmps
    trap - EXIT INT TERM HUP
    echo "helix-llvm-plugin: failed to build ${plugin_name}" >&2
    exit 1
  fi

  printf '%s\n' "$expected_stamp" > "$TMP_STAMP"
  mv -f "$TMP_OUT" "$out_file"
  TMP_OUT=""
  mv -f "$TMP_STAMP" "$stamp_file"
  TMP_STAMP=""
  cleanup_lock_and_tmps
  trap - EXIT INT TERM HUP

  echo "helix-llvm-plugin: built ${out_file}" >&2
  print_path "$out_file"
}

build_plugin() {
  build_one "$1" "lib$1.${EXT}" "$SHARED_HEADERS" "$LINK_FLAGS" ""
}

build_program() {
  case "$(llvm_config --host-target 2>/dev/null || true)" in
    *msvc*)
      program="helix-standalone.exe"
      # clang++ takes the libraries by name. A path is one of the computer that
      # built LLVM, for a part of LLVM that this program does not use.
      names=$(printf '%s\n' $(llvm_config --libnames) $(llvm_config --system-libs) |
        sed -n 's/^\([^/:]*\)\.lib$/-l\1/p' | tr '\n' ' ')
      libraries="-fuse-ld=lld -L $(llvm_config --libdir) $names"
      ;;
    *)
      program="helix-standalone"
      libraries="$(llvm_config --ldflags) $(llvm_config --libs | tr '\n' ' ')$(llvm_config --system-libs | tr '\n' ' ')-Wl,-rpath,$(llvm_config --libdir)"
      ;;
  esac
  build_one "HelixStandalone" "$program" \
    "$SHARED_HEADERS HelixStatepointPlugin.cpp" "" "$libraries"
}

case "$TARGET" in
  statepoint)
    build_plugin "HelixStatepointPlugin"
    ;;
  optimizer)
    build_plugin "HelixOptimizer"
    ;;
  program)
    build_program
    ;;
  all)
    build_plugin "HelixStatepointPlugin"
    build_plugin "HelixOptimizer"
    ;;
esac

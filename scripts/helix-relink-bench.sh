#!/usr/bin/env bash
set -euo pipefail

# =============================================================================
# Helix GC One-Command ReleaseFast Benchmark Relink & Quiet-Host Cleanup Helper
# =============================================================================
# Automates the exact pre-benchmark build ritual:
#   1. Detects `scala3PublishVersion` from `project/ScalaVersions.scala` (3.3.9)
#      so `nativelib3` binary compatibility matches ReleaseFast bench projects.
#   2. Optionally snapshots existing binaries (`--snapshot-tag <name>`) before
#      overwriting, ready for counterbalanced ABBA head-to-head runs.
#   3. Publishes `nativelib3` locally and relinks requested ReleaseFast targets
#      under `target/Release/` with `TMPDIR="$PWD/target/Debug"`.
#   4. Checks every link log for linker warnings (`helix_check_linker_warnings`).
#   5. Runs `sbt shutdown` in every touched sbt directory so zero background
#      JVMs linger and perturb `--require-quiet-host`.
#   6. Verifies every output binary is executable and newer than `gc/helix/*`.

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
source "$ROOT/scripts/helix-host-resources.sh"

TARGETS="http,sjsonnet,grpc"
SNAPSHOT_TAG=""
SKIP_PUBLISH=0
DRY_RUN=0

usage() {
  cat <<'EOF'
Usage: scripts/helix-relink-bench.sh [options]

Options:
  --targets LIST       Comma-separated targets (default: http,sjsonnet,grpc)
                       Supported: http, http_commix, sjsonnet, sjsonnet_commix,
                                  grpc, grpc_commix, scalafmt, scalafmt_commix, all
  --snapshot-tag TAG   Backup existing target binaries to *_snap_<TAG> before relinking
  --skip-publish       Skip `sbt ++<scala3PublishVersion> nativelib3/publishLocal`
  --dry-run            Print resolved commands and target paths without executing
  -h, --help           Show this help message
EOF
}

while [[ $# -gt 0 ]]; do
  case "$1" in
    --targets)
      [[ $# -ge 2 && -n "$2" ]] || { echo "ERROR: --targets requires a non-empty list." >&2; exit 2; }
      TARGETS="$2"
      shift 2
      ;;
    --targets=*)
      TARGETS="${1#--targets=}"
      [[ -n "$TARGETS" ]] || { echo "ERROR: --targets requires a non-empty list." >&2; exit 2; }
      shift
      ;;
    --snapshot-tag)
      [[ $# -ge 2 && -n "$2" ]] || { echo "ERROR: --snapshot-tag requires a non-empty tag." >&2; exit 2; }
      SNAPSHOT_TAG="$2"
      shift 2
      ;;
    --snapshot-tag=*)
      SNAPSHOT_TAG="${1#--snapshot-tag=}"
      [[ -n "$SNAPSHOT_TAG" ]] || { echo "ERROR: --snapshot-tag requires a non-empty tag." >&2; exit 2; }
      shift
      ;;
    --skip-publish)
      SKIP_PUBLISH=1
      shift
      ;;
    --dry-run)
      DRY_RUN=1
      shift
      ;;
    -h|--help)
      usage
      exit 0
      ;;
    *)
      echo "ERROR: Unknown argument '$1' (run with --help)." >&2
      exit 2
      ;;
  esac
done

SCALA3_VER="$(
  awk -F'"' '/scala3PublishVersion[[:space:]]*=/{print $2; exit}' \
    "$ROOT/project/ScalaVersions.scala" 2>/dev/null || true
)"
[[ -n "$SCALA3_VER" ]] || SCALA3_VER="3.3.9"

BENCH_HEAD_DIR="$ROOT/target/Release/bench_head_vs_commix"
STRESS_DIR="$ROOT/target/Release/helix_stress_suite"
LOG_DIR="$ROOT/target/Debug/relink_bench_logs"
mkdir -p "$LOG_DIR"
export TMPDIR="$ROOT/target/Debug"

if [[ "$TARGETS" == "all" ]]; then
  TARGETS="http,http_commix,sjsonnet,sjsonnet_commix,grpc,grpc_commix,scalafmt,scalafmt_commix"
fi

BENCH_TASKS=()
STRESS_TASKS=()
OUT_BINS=()
SNAP_PAIRS=()

IFS=',' read -r -a RAW_TARGETS <<< "$TARGETS"
for t in "${RAW_TARGETS[@]}"; do
  case "$t" in
    http)
      BENCH_TASKS+=("httpHelix/nativeLink")
      bin="$BENCH_HEAD_DIR/httpHelix/target/scala-${SCALA3_VER}/httphelix"
      OUT_BINS+=("$bin")
      SNAP_PAIRS+=("${bin}|${BENCH_HEAD_DIR}/httpHelix_snap_${SNAPSHOT_TAG}")
      ;;
    http_commix)
      BENCH_TASKS+=("httpCommix/nativeLink")
      bin="$BENCH_HEAD_DIR/httpCommix/target/scala-${SCALA3_VER}/httpcommix"
      OUT_BINS+=("$bin")
      SNAP_PAIRS+=("${bin}|${BENCH_HEAD_DIR}/httpCommix_snap_${SNAPSHOT_TAG}")
      ;;
    sjsonnet)
      BENCH_TASKS+=("sjsonnetHelix/nativeLink")
      bin="$BENCH_HEAD_DIR/sjsonnetHelix/target/scala-${SCALA3_VER}/sjsonnethelix"
      OUT_BINS+=("$bin")
      SNAP_PAIRS+=("${bin}|${BENCH_HEAD_DIR}/sjsonnetHelix_snap_${SNAPSHOT_TAG}")
      ;;
    sjsonnet_commix)
      BENCH_TASKS+=("sjsonnetCommix/nativeLink")
      bin="$BENCH_HEAD_DIR/sjsonnetCommix/target/scala-${SCALA3_VER}/sjsonnetcommix"
      OUT_BINS+=("$bin")
      SNAP_PAIRS+=("${bin}|${BENCH_HEAD_DIR}/sjsonnetCommix_snap_${SNAPSHOT_TAG}")
      ;;
    grpc)
      STRESS_TASKS+=("grpcHelix/nativeLink")
      bin="$STRESS_DIR/grpcHelix/target/scala-${SCALA3_VER}/grpchelix"
      OUT_BINS+=("$bin")
      SNAP_PAIRS+=("${bin}|${STRESS_DIR}/grpcHelix_snap_${SNAPSHOT_TAG}")
      ;;
    grpc_commix)
      STRESS_TASKS+=("grpcCommix/nativeLink")
      bin="$STRESS_DIR/grpcCommix/target/scala-${SCALA3_VER}/grpccommix"
      OUT_BINS+=("$bin")
      SNAP_PAIRS+=("${bin}|${STRESS_DIR}/grpcCommix_snap_${SNAPSHOT_TAG}")
      ;;
    scalafmt)
      STRESS_TASKS+=("scalafmtHelix/nativeLink")
      bin="$STRESS_DIR/scalafmtHelix/target/scala-${SCALA3_VER}/scalafmthelix"
      OUT_BINS+=("$bin")
      SNAP_PAIRS+=("${bin}|${STRESS_DIR}/scalafmtHelix_snap_${SNAPSHOT_TAG}")
      ;;
    scalafmt_commix)
      STRESS_TASKS+=("scalafmtCommix/nativeLink")
      bin="$STRESS_DIR/scalafmtCommix/target/scala-${SCALA3_VER}/scalafmtcommix"
      OUT_BINS+=("$bin")
      SNAP_PAIRS+=("${bin}|${STRESS_DIR}/scalafmtCommix_snap_${SNAPSHOT_TAG}")
      ;;
    '')
      ;;
    *)
      echo "ERROR: Unknown target '$t' (run with --help)." >&2
      exit 2
      ;;
  esac
done

if [[ "${#OUT_BINS[@]}" -eq 0 ]]; then
  echo "ERROR: --targets resolved to 0 binaries." >&2
  exit 2
fi

echo "=== [helix-relink-bench] scala3=${SCALA3_VER} targets=${TARGETS} skip_publish=${SKIP_PUBLISH} dry_run=${DRY_RUN} ==="

if [[ -n "$SNAPSHOT_TAG" ]]; then
  for pair in "${SNAP_PAIRS[@]}"; do
    src="${pair%%|*}"
    dst="${pair#*|}"
    if [[ -x "$src" ]]; then
      if [[ "$DRY_RUN" -eq 1 ]]; then
        echo "[dry-run] cp -f '$src' '$dst'"
      else
        cp -f "$src" "$dst"
        echo "  [snapshot] $src -> $dst"
      fi
    fi
  done
fi

if [[ "$SKIP_PUBLISH" -eq 0 ]]; then
  if [[ "$DRY_RUN" -eq 1 ]]; then
    echo "[dry-run] (cd '$ROOT' && sbt --batch '++${SCALA3_VER}' 'nativelib3/publishLocal' && sbt shutdown)"
  else
    echo "=== [1] Publishing nativelib3 (${SCALA3_VER}) ==="
    (cd "$ROOT" && sbt --batch "++${SCALA3_VER}" "nativelib3/publishLocal" && (sbt shutdown || true))
  fi
fi

run_sbt_link_dir() {
  local label="$1"
  local dir="$2"
  shift 2
  local tasks=("$@")
  [[ "${#tasks[@]}" -gt 0 ]] || return 0
  if [[ ! -f "$dir/build.sbt" ]]; then
    echo "ERROR: Missing $dir/build.sbt for ${label} targets (${tasks[*]})." >&2
    exit 1
  fi
  local log_file="$LOG_DIR/${label}_relink.log"
  if [[ "$DRY_RUN" -eq 1 ]]; then
    echo "[dry-run] (cd '$dir' && sbt --batch ${tasks[*]} && sbt shutdown)"
    return 0
  fi
  echo "=== [relink:${label}] ${tasks[*]} ==="
  (cd "$dir" && sbt --batch "${tasks[@]}") 2>&1 | tee "$log_file"
  (cd "$dir" && (sbt shutdown || true)) >/dev/null 2>&1 || true
  helix_check_linker_warnings "helix-relink-bench:${label}" "$log_file"
}

if [[ "${#BENCH_TASKS[@]}" -gt 0 ]]; then
  run_sbt_link_dir "bench_head_vs_commix" "$BENCH_HEAD_DIR" "${BENCH_TASKS[@]}"
fi
if [[ "${#STRESS_TASKS[@]}" -gt 0 ]]; then
  run_sbt_link_dir "helix_stress_suite" "$STRESS_DIR" "${STRESS_TASKS[@]}"
fi

if [[ "$DRY_RUN" -eq 1 ]]; then
  echo "=== [dry-run] Expected outputs ==="
  for bin in "${OUT_BINS[@]}"; do
    echo "  $bin"
  done
  exit 0
fi

# Verify every linked binary exists, is executable, and is strictly fresh vs gc/helix sources.
NEWEST_SRC=""
for src in "$ROOT"/nativelib/src/main/resources/scala-native/gc/helix/*.c \
           "$ROOT"/nativelib/src/main/resources/scala-native/gc/helix/*.h; do
  [[ -f "$src" ]] || continue
  if [[ -z "$NEWEST_SRC" || "$src" -nt "$NEWEST_SRC" ]]; then
    NEWEST_SRC="$src"
  fi
done

for bin in "${OUT_BINS[@]}"; do
  if [[ ! -x "$bin" ]]; then
    echo "ERROR: Expected executable binary missing after relink: $bin" >&2
    exit 1
  fi
  if [[ -n "$NEWEST_SRC" && "$bin" == *helix* && "$NEWEST_SRC" -nt "$bin" ]]; then
    echo "ERROR: Relinked binary is older than $NEWEST_SRC: $bin" >&2
    exit 1
  fi
  ls -la "$bin"
done

echo "=== [helix-relink-bench] ALL TARGETS FRESH & SBT SERVERS STOPPED ==="

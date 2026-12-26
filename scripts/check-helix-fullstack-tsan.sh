#!/usr/bin/env bash
set -euo pipefail

# =============================================================================
# Helix GC Full-Stack Scala 3 + C Runtime ThreadSanitizer Verification Harness
# =============================================================================
# Builds and executes a real multi-threaded Scala 3 Native binary under
# `Sanitizer.ThreadSanitizer` (LLVM `sanitize_thread` on generated Scala IR +
# `-fsanitize=thread` on `gc/helix/*.c`, `eh.c`, and runtime C files) strictly
# inside `target/Debug/fullstack_tsan/` (never `/tmp` or `/var/folders`).
#
# Verifies end-to-end:
#   1. Non-vacuous Scala-side TSan instrumentation (`__tsan_func_entry` /
#      `__tsan_read` / `__tsan_write` linked into compiled Scala methods).
#   2. 4-thread concurrent object/array allocation, mutation, LVB/SATB/card
#      barriers, `System.arraycopy`, and Young/Old/Full GC cycles.
#   3. Wave D1 in-flight exception rooting (`try`/`catch`/`finally`/rethrow).
#   4. Wave K1b `WeakReference` + `ReferenceQueue` drainage.
#   5. Wave K4 lock-free `GC.getPauseInfoCount` / `GC.getPauseInfo` seqlock
#      concurrent reader.
#   6. Wave D2 `GC.dumpHeapHprof` (redacted + live-only/omit + pin forensics)
#      strictly validated by `scripts/inspect-helix-hprof.py --validate
#      --dominators --pins`.
#   7. Strict 0-TSan-warning gate (`halt_on_error=1:exitcode=66`).
#
# Usage:
#   ./scripts/check-helix-fullstack-tsan.sh [--compressed] [--publish] [--keep-hprof]
# Note: `--publish` incrementally refreshes `toolsJVM2_12`, `nativelib3`, and
# `javalib3` into `~/.ivy2/local` (assuming `sbt-scala-native`, `nscplugin`,
# `clib`, `posixlib`, `auxlib`, and `scalalib` are already published at the same
# SNAPSHOT version). On a fresh checkout, run `sbt publishLocal` first.

COMPRESSED=0
DO_PUBLISH=0
KEEP_HPROF=0
while [[ $# -gt 0 ]]; do
  case "$1" in
    --compressed) COMPRESSED=1; shift ;;
    --publish)    DO_PUBLISH=1; shift ;;
    --keep-hprof) KEEP_HPROF=1; shift ;;
    -h|--help)
      echo "Usage: $0 [--compressed] [--publish] [--keep-hprof]"
      exit 0
      ;;
    *)
      echo "Unknown option: $1" >&2
      exit 2
      ;;
  esac
done

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
SCALA_VER="${HELIX_TSAN_SCALA_VERSION:-3.3.9}"

BASE_VER="$(sed -n 's/.*val baseVersion = "\([^"]*\)".*/\1/p; /val baseVersion = /q' "$ROOT/project/ScalaNativeBuildInfo.scala")"
if [[ -z "$BASE_VER" ]]; then
  echo "ERROR: Unable to read baseVersion from project/ScalaNativeBuildInfo.scala" >&2
  exit 1
fi
SN_VER="${HELIX_TSAN_SN_VERSION:-${BASE_VER}-SNAPSHOT}"

if [[ "$DO_PUBLISH" -eq 1 ]]; then
  echo "=== [Full-Stack TSan] Publishing local tools + ++${SCALA_VER} nativelib3/javalib3 (${SN_VER}) ==="
  (cd "$ROOT" && sbt "toolsJVM2_12/publishLocal; ++${SCALA_VER} nativelib3/publishLocal; ++${SCALA_VER} javalib3/publishLocal")
else
  echo "=== [Full-Stack TSan] Using previously published ${SN_VER} artifacts from ~/.ivy2/local (pass --publish after runtime edits) ==="
fi

LABEL="wide"
COMP_LINE=".withGarbageCollectorConfig(_.withCompressedReferences(false))"
if [[ "$COMPRESSED" -eq 1 ]]; then
  LABEL="compressed"
  COMP_LINE=".withGarbageCollectorConfig(_.withCompressedReferences(true))"
fi

WORK_DIR="$ROOT/target/Debug/fullstack_tsan_${LABEL}"
mkdir -p "$WORK_DIR/project" "$WORK_DIR/src/main/scala"
export TMPDIR="$WORK_DIR"

cat > "$WORK_DIR/project/build.properties" <<'EOF'
sbt.version=1.10.11
EOF

cat > "$WORK_DIR/project/plugins.sbt" <<EOF
addSbtPlugin("org.scala-native" % "sbt-scala-native" % "${SN_VER}")
EOF

cat > "$WORK_DIR/build.sbt" <<EOF
import scala.scalanative.build._

enablePlugins(ScalaNativePlugin)

scalaVersion := "${SCALA_VER}"
name := "helixFullStackTsan"

nativeConfig ~= { c =>
  c.withGC(GC.helix)
    .withMode(Mode.debug)
    .withLTO(LTO.none)
    .withMultithreading(true)
    .withSanitizer(Sanitizer.ThreadSanitizer)
    .withOptimize(true)
    ${COMP_LINE}
}
EOF

cat > "$WORK_DIR/src/main/scala/Main.scala" <<'EOF'
import java.lang.ref.{ReferenceQueue, WeakReference}
import java.util.concurrent.atomic.{AtomicBoolean, AtomicInteger, AtomicLong}
import scala.scalanative.runtime.{ByteArray, GC, Intrinsics}
import scala.scalanative.unsafe._
import scala.scalanative.unsigned._

object Main {
  class BaseNode(var tag: Int, var baseRef: AnyRef)
  final class SubNode(tag: Int, baseRef: AnyRef, var subRef: AnyRef, var payload: Array[Byte])
      extends BaseNode(tag, baseRef)

  @volatile var globalPinnedSentinel: Array[Byte] = _
  @volatile var globalHolder: SubNode = _
  @volatile var globalPtrBox: Ptr[Byte] = _

  private final class ProbeException(val code: Int, val carrier: AnyRef)
      extends RuntimeException(s"probe-$code")

  @noinline private def throwWithNestedFinally(i: Int): Int = {
    val liveObj = new SubNode(i, new BaseNode(i, null), null, new Array[Byte](64))
    try {
      try {
        throw new ProbeException(i, liveObj)
      } finally {
        // Trigger allocations during unwinding/finally so Wave D1 in-flight
        // rooting + rethrow refresh are exercised under concurrent GC.
        val tmp = new Array[Byte](128)
        tmp(0) = (i & 0x7f).toByte
      }
    } catch {
      case ex: ProbeException =>
        val sub = ex.carrier.asInstanceOf[SubNode]
        if (ex.code != i || sub.tag != i) {
          throw new AssertionError(s"corrupted in-flight exception: ${ex.code} != $i")
        }
        sub.payload.length + ex.code
    }
  }

  @noinline private def makeEphemeralWeakRefs(
      refQueue: ReferenceQueue[AnyRef],
      count: Int
  ): Array[WeakReference[AnyRef]] = {
    val weakRefs = new Array[WeakReference[AnyRef]](count)
    var wi = 0
    while (wi < count) {
      val ephemeral = new Array[Byte](4096)
      weakRefs(wi) = new WeakReference[AnyRef](ephemeral, refQueue)
      wi += 1
    }
    weakRefs
  }

  def main(args: Array[String]): Unit = {
    val hprofRedactPath = if (args.length > 0) args(0) else "fullstack_redact.hprof"
    val hprofOmitPath = if (args.length > 1) args(1) else "fullstack_omit.hprof"

    // 1. Allocate pinned sentinel + hierarchy + interior Ptr target for HPROF forensics.
    val pinned = new Array[Byte](24576)
    pinned(0) = 0x5a.toByte
    pinned(pinned.length - 1) = 0x7e.toByte
    GC.pin(Intrinsics.castObjectToRawPtr(pinned))
    globalPinnedSentinel = pinned

    val baseLeaf = new BaseNode(101, "helix-base-leaf")
    val subLeaf = new BaseNode(202, "helix-sub-leaf")
    globalHolder = new SubNode(303, baseLeaf, subLeaf, pinned)
    globalPtrBox = pinned.asInstanceOf[ByteArray].at(pinned.length - 1)

    // 2. WeakReference + ReferenceQueue verification (Wave K1b).
    val refQueue = new ReferenceQueue[AnyRef]()
    val weakRefs = makeEphemeralWeakRefs(refQueue, 64)
    var wi = 0

    // 3. Concurrent multi-threaded mutator + exception + pause-info seqlock stress.
    val stop = new AtomicBoolean(false)
    val errors = new AtomicInteger(0)
    val opsDone = new AtomicLong(0L)
    val pauseReads = new AtomicLong(0L)

    val pauseReader = new Thread(() => {
      val fields = stackalloc[Long](10)
      while (!stop.get()) {
        val cnt = GC.getPauseInfoCount().toLong
        if (cnt > 0L) {
          if (GC.getPauseInfo(0.toCSize, fields, 10.toCSize)) {
            // fields[0] is the monotonic 1-based pauseId (strictly > 0).
            if ((!fields) <= 0L) errors.incrementAndGet()
            pauseReads.incrementAndGet()
          }
        }
        Thread.`yield`()
      }
    })
    pauseReader.start()

    val workerCount = 4
    val workers = Array.tabulate(workerCount) { tid =>
      new Thread(() => {
        try {
          val ring = new Array[AnyRef](64)
          var iter = 0
          while (iter < 1500) {
            val bytes = new Array[Byte](256 + ((iter * 37) & 511))
            bytes(0) = (iter & 0x7f).toByte
            val b = new BaseNode(iter, ring((iter + 7) & 63))
            val s = new SubNode(iter ^ tid, b, ring((iter + 13) & 63), bytes)
            ring(iter & 63) = s
            if ((iter & 15) == 0) {
              val copy = new Array[AnyRef](32)
              System.arraycopy(ring, 0, copy, 0, 32)
              ring((iter + 1) & 63) = copy
            }
            if ((iter & 31) == 0) {
              val r = throwWithNestedFinally(iter)
              if (r != 64 + iter) errors.incrementAndGet()
            }
            if ((iter & 255) == 127 && tid == 0) {
              System.gc()
            }
            iter += 1
          }
          opsDone.addAndGet(iter.toLong)
          ()
        } catch {
          case t: Throwable =>
            t.printStackTrace()
            errors.incrementAndGet()
            ()
        }
      })
    }
    workers.foreach(_.start())
    workers.foreach(_.join())
    stop.set(true)
    pauseReader.join()

    if (errors.get() != 0) {
      throw new AssertionError(s"Worker/pause-reader errors: ${errors.get()}")
    }
    if (opsDone.get() != workerCount.toLong * 1500L) {
      throw new AssertionError(s"Unexpected opsDone: ${opsDone.get()}")
    }

    // Trigger explicit collection so ephemeral WeakReferences clear and
    // enqueue onto ReferenceQueue (bounded poll exercises Wave K1b async drain).
    System.gc()
    var cleared = 0
    wi = 0
    while (wi < weakRefs.length) {
      if (weakRefs(wi).get() == null) cleared += 1
      wi += 1
    }
    // Conservative stack scanning may retain at most a few loop-local refs,
    // so require at least half of the 64 ephemeral WeakReferences to clear.
    if (cleared < weakRefs.length / 2) {
      throw new AssertionError(s"Too few ephemeral WeakReferences cleared: $cleared/${weakRefs.length}")
    }
    var enqueued = 0
    val pollDeadline = System.nanoTime() + 1000000000L
    while (enqueued < cleared && System.nanoTime() < pollDeadline) {
      var ref = refQueue.poll()
      while (ref ne null) {
        enqueued += 1
        ref = refQueue.poll()
      }
      if (enqueued < cleared) {
        Thread.sleep(5L)
      }
    }
    if (enqueued == 0) {
      throw new AssertionError(s"ReferenceQueue remained empty despite cleared=$cleared")
    }

    // 4. Streaming HPROF 1.0.2 dumps from real Scala 3 runtime (Wave D2).
    Zone.acquire { implicit z =>
      val p1 = toCString(hprofRedactPath)
      val p2 = toCString(hprofOmitPath)
      val ok1 = GC.dumpHeapHprof(p1, GC.HprofFlags.RedactPrimitives | GC.HprofFlags.PinRoots)
      val ok2 = GC.dumpHeapHprof(
        p2,
        GC.HprofFlags.OmitPrimitives | GC.HprofFlags.LiveOnly | GC.HprofFlags.PinRoots
      )
      if (!ok1 || !ok2) {
        throw new AssertionError(s"GC.dumpHeapHprof failed: ok1=$ok1 ok2=$ok2")
      }
    }

    val finalPauses = GC.getPauseInfoCount().toLong
    if (finalPauses <= 0L) {
      throw new AssertionError(s"Expected positive GC.getPauseInfoCount(), got $finalPauses")
    }
    if (pauseReads.get() <= 0L) {
      throw new AssertionError(s"Expected positive pauseReads from concurrent seqlock reader, got ${pauseReads.get()}")
    }
    println(
      s"FULLSTACK_TSAN_SCALA_PASS ops=${opsDone.get()} pauses=$finalPauses " +
        s"pauseReads=${pauseReads.get()} weakCleared=$cleared/${weakRefs.length} " +
        s"weakEnqueued=$enqueued"
    )
  }
}
EOF

echo "=== [Full-Stack TSan ($LABEL)] Linking Scala ${SCALA_VER} + Helix GC (${SN_VER}) ==="
(cd "$WORK_DIR" && sbt --batch "nativeLink")

SCALA_TARGET_DIR="$WORK_DIR/target/scala-${SCALA_VER}"
BIN="$SCALA_TARGET_DIR/helixfullstacktsan"
if [[ ! -x "$BIN" ]]; then
  BIN="$(find "$SCALA_TARGET_DIR" -maxdepth 2 -type f -perm -111 -name 'helixfullstacktsan*' -print -quit)"
fi
if [[ -z "$BIN" || ! -x "$BIN" ]]; then
  echo "ERROR: Linked full-stack TSan binary not found under $SCALA_TARGET_DIR" >&2
  exit 1
fi

echo "=== [Full-Stack TSan ($LABEL)] Verifying non-vacuous Scala + Helix C TSan instrumentation ==="
MAIN_OBJ=""
while IFS= read -r obj; do
  if nm "$obj" 2>/dev/null | grep "throwWithNestedFinally" >/dev/null 2>&1; then
    MAIN_OBJ="$obj"
    break
  fi
done < <(find "$SCALA_TARGET_DIR" -name '*.bc.o' | sort)
if [[ -z "$MAIN_OBJ" ]]; then
  echo "ERROR: Could not locate compiled Scala Main .bc.o under $SCALA_TARGET_DIR" >&2
  exit 1
fi
MAIN_UNDEFS="$(nm -u "$MAIN_OBJ" 2>/dev/null || true)"
if ! grep -q "__tsan_func_entry" <<<"$MAIN_UNDEFS"; then
  echo "ERROR: __tsan_func_entry missing from compiled Scala object $MAIN_OBJ" >&2
  exit 1
fi
if ! grep -q "__tsan_write" <<<"$MAIN_UNDEFS"; then
  echo "ERROR: __tsan_write missing from compiled Scala object $MAIN_OBJ" >&2
  exit 1
fi
echo "  [PASS] Confirmed __tsan_func_entry and __tsan_write inside compiled Scala object $(basename "$MAIN_OBJ")"

for c_obj_name in HelixHeap.c.o HelixBarrier.c.o eh.c.o; do
  C_OBJ="$(find "$SCALA_TARGET_DIR" -name "$c_obj_name" -print -quit)"
  if [[ -z "$C_OBJ" ]]; then
    echo "ERROR: Could not locate compiled C runtime object $c_obj_name under $SCALA_TARGET_DIR" >&2
    exit 1
  fi
  C_UNDEFS="$(nm -u "$C_OBJ" 2>/dev/null || true)"
  if ! grep -q "__tsan_func_entry" <<<"$C_UNDEFS"; then
    echo "ERROR: __tsan_func_entry missing from compiled C runtime object $C_OBJ" >&2
    exit 1
  fi
  if ! grep -Eq "__tsan_(read|write|atomic)" <<<"$C_UNDEFS"; then
    echo "ERROR: __tsan_{read,write,atomic}* missing from compiled C runtime object $C_OBJ" >&2
    exit 1
  fi
done
echo "  [PASS] Confirmed __tsan_func_entry and __tsan_{read,write,atomic}* inside HelixHeap.c.o, HelixBarrier.c.o, and eh.c.o"

HPROF_REDACT="$WORK_DIR/fullstack_${LABEL}_redact.hprof"
HPROF_OMIT="$WORK_DIR/fullstack_${LABEL}_omit.hprof"
RUN_LOG="$WORK_DIR/run_${LABEL}.log"
rm -f "$HPROF_REDACT" "$HPROF_OMIT" "$RUN_LOG"

echo "=== [Full-Stack TSan ($LABEL)] Running multi-threaded Scala 3 workload under TSan ==="
TSAN_OPTIONS="halt_on_error=1:exitcode=66:second_deadlock_stack=1" \
GC_INITIAL_HEAP_SIZE="16M" \
GC_MAXIMUM_HEAP_SIZE="64M" \
GC_HELIX_REGION_SIZE="256K" \
  "$BIN" "$HPROF_REDACT" "$HPROF_OMIT" 2>&1 | tee "$RUN_LOG"

if grep -q "WARNING: ThreadSanitizer" "$RUN_LOG"; then
  echo "FAIL: ThreadSanitizer reported a race/warning!" >&2
  exit 1
fi
if ! grep -q "FULLSTACK_TSAN_SCALA_PASS" "$RUN_LOG"; then
  echo "FAIL: Missing FULLSTACK_TSAN_SCALA_PASS marker!" >&2
  exit 1
fi

echo "=== [Full-Stack TSan ($LABEL)] Validating Scala-generated HPROF snapshots ==="
python3 "$ROOT/scripts/inspect-helix-hprof.py" "$HPROF_REDACT" --validate --dominators --pins --top 15
python3 "$ROOT/scripts/inspect-helix-hprof.py" "$HPROF_OMIT" --validate --dominators --pins --top 15
python3 "$ROOT/scripts/inspect-helix-hprof.py" "$HPROF_REDACT" --validate --dominators --pins --json | \
  python3 -c 'import json,sys; d=json.load(sys.stdin); assert d["valid"] and d["objects"] > 50 and len(d["pinRegions"]) >= 1; print("FULLSTACK_HPROF_JSON_OK classes=", d["classes"], "objs=", d["objects"], "pins=", len(d["pinRegions"]))'

if [[ "$KEEP_HPROF" -eq 0 ]]; then
  rm -f "$HPROF_REDACT" "$HPROF_OMIT"
fi

echo "=== FULLSTACK_TSAN_${LABEL}_ALL_PASS ==="

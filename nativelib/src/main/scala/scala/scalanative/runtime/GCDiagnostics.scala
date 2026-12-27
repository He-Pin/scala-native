package scala.scalanative
package runtime

import scala.scalanative.unsafe._
import scala.scalanative.unsigned._

/** User-facing diagnostics, telemetry, profiling, and retention forensics for
 *  the Scala Native garbage collector.
 *
 *  All operations degrade cleanly on collectors or targets that do not support
 *  a given capability (returning `false`, `0L`, or empty snapshots with zero
 *  steady-state overhead when disabled).
 */
object GCDiagnostics {

  private final val PauseFieldCount = 10
  private final val DefaultMaxReportBytes = 8192

  /** Immutable snapshot of a single stop-the-world (STW) GC pause from the
   *  collector's zero-allocation telemetry ring.
   */
  final class PauseSnapshot(
      val sequence: Long,
      val startNanos: Long,
      val ttspNanos: Long,
      val workNanos: Long,
      val totalNanos: Long,
      val phase: Int,
      val flags: Long,
      val freeBytes: Long,
      val committedBytes: Long,
      val pinnedRegions: Long
  ) {
    def isYoungActive: Boolean = (flags & 1L) != 0L
    def isOldActive: Boolean = (flags & 2L) != 0L

    override def toString(): String =
      s"PauseSnapshot(seq=$sequence, ttspNs=$ttspNanos, workNs=$workNanos, " +
        s"totalNs=$totalNanos, phase=$phase, young=$isYoungActive, " +
        s"old=$isOldActive, freeBytes=$freeBytes, " +
        s"committedBytes=$committedBytes, pinnedRegions=$pinnedRegions)"
  }

  /** Total number of STW pauses observed since process start (`0` if the active
   *  collector does not record structured pause snapshots).
   */
  def pauseCount: Long =
    GC.getPauseInfoCount().toLong

  /** Returns up to `maxCount` most recent STW pause snapshots ordered from most
   *  recent (`index 0`) to oldest within the collector's ring buffer.
   */
  def recentPauses(maxCount: Int = 64): scala.Array[PauseSnapshot] = {
    if (maxCount <= 0) return new scala.Array[PauseSnapshot](0)
    val total = GC.getPauseInfoCount().toLong
    if (total <= 0L) return new scala.Array[PauseSnapshot](0)
    val limit =
      if (total < maxCount.toLong) total.toInt
      else maxCount
    val fields: Ptr[Long] = fromRawPtr[Long](
      Intrinsics.stackalloc[Long](Intrinsics.castIntToRawSize(PauseFieldCount))
    )
    val buf = new scala.collection.mutable.ArrayBuffer[PauseSnapshot](limit)
    var idx = 0
    while (idx < limit &&
        GC.getPauseInfo(
          idx.toUSize,
          fields,
          PauseFieldCount.toUSize
        )) {
      buf += new PauseSnapshot(
        sequence = fields(0),
        startNanos = fields(1),
        ttspNanos = fields(2),
        workNanos = fields(3),
        totalNanos = fields(4),
        phase = fields(5).toInt,
        flags = fields(6),
        freeBytes = fields(7),
        committedBytes = fields(8),
        pinnedRegions = fields(9)
      )
      idx += 1
    }
    buf.toArray
  }

  /** Streams a standard HPROF 1.0.2 binary heap snapshot to `path`. */
  def dumpHeapHprof(
      path: String,
      liveOnly: Boolean = false,
      omitPrimitives: Boolean = false,
      redactPrimitives: Boolean = false,
      pinRoots: Boolean = true
  ): Boolean = {
    if (path == null) throw new NullPointerException("path")
    if (path.isEmpty) return false
    var flags: CInt = 0
    if (omitPrimitives) flags |= GC.HprofFlags.OmitPrimitives
    if (redactPrimitives) flags |= GC.HprofFlags.RedactPrimitives
    if (liveOnly) flags |= GC.HprofFlags.LiveOnly
    if (pinRoots) flags |= GC.HprofFlags.PinRoots
    Zone.acquire { implicit z =>
      GC.dumpHeapHprof(toCString(path), flags)
    }
  }

  /** Enables or disables the in-memory Perfetto / Chrome Trace Event JSON
   *  recorder at runtime (`0` heap/CPU cost while disabled).
   */
  def setPerfettoTraceEnabled(enabled: Boolean): Boolean =
    GC.setPerfettoTraceEnabled(enabled)

  /** Returns `true` when Perfetto Trace Event JSON recording is active. */
  def isPerfettoTraceEnabled: Boolean =
    GC.isPerfettoTraceEnabled()

  /** Writes the buffered Perfetto / Chrome Trace Event JSON timeline to `path`.
   */
  def dumpPerfettoTrace(path: String): Boolean = {
    if (path == null) throw new NullPointerException("path")
    if (path.isEmpty) return false
    Zone.acquire { implicit z =>
      GC.dumpPerfettoTrace(toCString(path))
    }
  }

  /** Sets the mean byte interval for TLAB-boundary geometric allocation
   *  sampling (`0L` disables sampling).
   */
  def setAllocSampleBytes(meanBytes: Long): Boolean = {
    if (meanBytes < 0L)
      throw new IllegalArgumentException("meanBytes must be >= 0")
    GC.setAllocSampleRate(meanBytes.toUSize)
  }

  /** Current mean byte interval for allocation sampling (`0L` when disabled).
   */
  def allocSampleBytes: Long =
    GC.getAllocSampleRate().toLong

  /** Writes the aggregated allocation profile (summary header + collapsed
   *  stacks for `flamegraph.pl` / Speedscope) to `path`.
   */
  def dumpAllocProfile(path: String): Boolean = {
    if (path == null) throw new NullPointerException("path")
    if (path.isEmpty) return false
    Zone.acquire { implicit z =>
      GC.dumpAllocProfile(toCString(path))
    }
  }

  /** Explains why `target` remains retained or pinned in the heap. */
  def explainRetention(
      target: Object,
      maxReportBytes: Int = DefaultMaxReportBytes
  ): String = {
    if (target == null) return ""
    val rawPtr = Intrinsics.castObjectToRawPtr(target)
    explainRawPtrRetention(rawPtr, 0.toUSize, maxReportBytes)
  }

  /** Explains why raw heap address range `[address, address + sizeBytes)`
   *  remains retained or pinned.
   */
  def explainAddressRetention(
      address: Long,
      sizeBytes: Long = 0L,
      maxReportBytes: Int = DefaultMaxReportBytes
  ): String = {
    if (address == 0L || sizeBytes < 0L) return ""
    val rawPtr = Intrinsics.castLongToRawPtr(address)
    explainRawPtrRetention(rawPtr, sizeBytes.toUSize, maxReportBytes)
  }

  /** Explains why heap region `regionId` remains retained or pinned without
   *  placing any heap pointer on the caller's stack.
   */
  def explainRegionRetention(
      regionId: Int,
      maxReportBytes: Int = DefaultMaxReportBytes
  ): String = {
    if (regionId < 0 || maxReportBytes <= 1) return ""
    Zone.acquire { implicit z =>
      val cap = maxReportBytes.toUSize
      val outBuf: CString = z.alloc(cap)
      outBuf(0) = 0.toByte
      GC.explainRegionRetention(regionId, outBuf, cap)
      fromCString(outBuf)
    }
  }

  private def explainRawPtrRetention(
      rawPtr: RawPtr,
      size: CSize,
      maxReportBytes: Int
  ): String = {
    if (maxReportBytes <= 1) return ""
    Zone.acquire { implicit z =>
      val cap = maxReportBytes.toUSize
      val outBuf: CString = z.alloc(cap)
      outBuf(0) = 0.toByte
      GC.explainRetention(rawPtr, size, outBuf, cap)
      fromCString(outBuf)
    }
  }
}

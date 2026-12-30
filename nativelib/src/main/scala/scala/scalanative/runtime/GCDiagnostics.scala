package scala.scalanative
package runtime

import scala.concurrent.duration.FiniteDuration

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
  private final val AllocStallFieldCount = 8
  private final val NativeMemoryFieldCount = 24
  private final val DefaultMaxReportBytes = 8192

  /** Memory pressure threshold in permille (`900` out of `1000`) at which Helix
   *  GC enters the Redline zone at the active heap ceiling.
   */
  final val RedlinePressurePermille: Int = 900

  /** Immutable snapshot of the collector's native memory footprint across
   *  managed heap physical page states, mapped metadata categories, internal
   *  runtime/diagnostic buffers, Scala Native zones, C allocator stats, and OS
   *  process RSS. Fields unavailable on the current platform or target are
   *  reported as `-1L`. `otherNativeBytes` is the non-negative residual of
   *  `processCurrentRssBytes` above resident heap pages and C allocator
   *  committed bytes (it includes resident OS-mapped metadata pages, touched
   *  thread-stack pages, executables/shared libraries, and direct native
   *  mappings).
   */
  final class NativeMemorySnapshot(
      val heapReservedBytes: Long,
      val heapCommittedBytes: Long,
      val heapUsedBytes: Long,
      val heapFreeDirtyBytes: Long,
      val heapFreeMuzzyBytes: Long,
      val heapFreeCleanBytes: Long,
      val metaRegionTableBytes: Long,
      val metaCardTableBytes: Long,
      val metaBitmapBytes: Long,
      val metaRSetBytes: Long,
      val metaOtherBytes: Long,
      val runtimeBuffersCurrentBytes: Long,
      val runtimeBuffersPeakBytes: Long,
      val diagnosticsCurrentBytes: Long,
      val diagnosticsPeakBytes: Long,
      val zoneCount: Long,
      val zoneClaimedBytes: Long,
      val zoneReservedBytes: Long,
      val libcMallocUsedBytes: Long,
      val libcMallocCommittedBytes: Long,
      val processCurrentRssBytes: Long,
      val processPeakRssBytes: Long,
      val threadStackBytes: Long,
      val otherNativeBytes: Long
  ) {
    def heapFreeTotalBytes: Long =
      NativeMemorySnapshot.sumAvailable3(
        heapFreeDirtyBytes,
        heapFreeMuzzyBytes,
        heapFreeCleanBytes
      )

    def metaTotalBytes: Long =
      NativeMemorySnapshot.sumAvailable5(
        metaRegionTableBytes,
        metaCardTableBytes,
        metaBitmapBytes,
        metaRSetBytes,
        metaOtherBytes
      )

    override def toString(): String =
      s"NativeMemorySnapshot(heapReserved=$heapReservedBytes, " +
        s"heapCommitted=$heapCommittedBytes, heapUsed=$heapUsedBytes, " +
        s"freeDirty=$heapFreeDirtyBytes, freeMuzzy=$heapFreeMuzzyBytes, " +
        s"freeClean=$heapFreeCleanBytes, metaTotal=$metaTotalBytes, " +
        s"runtimeBufs=$runtimeBuffersCurrentBytes/$runtimeBuffersPeakBytes, " +
        s"diagBufs=$diagnosticsCurrentBytes/$diagnosticsPeakBytes, " +
        s"zones=$zoneCount($zoneClaimedBytes/$zoneReservedBytes), " +
        s"libc=$libcMallocUsedBytes/$libcMallocCommittedBytes, " +
        s"rss=$processCurrentRssBytes/$processPeakRssBytes, " +
        s"threadStacks=$threadStackBytes, otherNative=$otherNativeBytes)"
  }

  private object NativeMemorySnapshot {
    def sumAvailable3(a: Long, b: Long, c: Long): Long = {
      var any = false
      var sum = 0L
      if (a >= 0L) { any = true; sum += a }
      if (b >= 0L) { any = true; sum += b }
      if (c >= 0L) { any = true; sum += c }
      if (any) sum else -1L
    }

    def sumAvailable5(a: Long, b: Long, c: Long, d: Long, e: Long): Long = {
      var any = false
      var sum = 0L
      if (a >= 0L) { any = true; sum += a }
      if (b >= 0L) { any = true; sum += b }
      if (c >= 0L) { any = true; sum += c }
      if (d >= 0L) { any = true; sum += d }
      if (e >= 0L) { any = true; sum += e }
      if (any) sum else -1L
    }
  }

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

  /** Immutable snapshot of active heap regions carrying explicit permanent pins
   *  (`GC.pin`) or scoped transient FFI pins (`GC.pinScoped`), excluding
   *  transient per-cycle conservative/stack roots.
   */
  final class ExplicitPinSnapshot(
      val permanentRegions: Long,
      val transientRegions: Long
  ) {
    def totalExplicitRegions: Long = permanentRegions + transientRegions

    override def toString(): String =
      s"ExplicitPinSnapshot(permanentRegions=$permanentRegions, " +
        s"transientRegions=$transientRegions)"
  }

  /** Queries active heap region counts carrying explicit permanent or scoped
   *  transient pins, or `None` on collectors without region-level pin
   *  accounting.
   */
  def explicitPinnedRegions(): Option[ExplicitPinSnapshot] = {
    val permPtr: Ptr[Long] = fromRawPtr[Long](
      Intrinsics.stackalloc[Long](Intrinsics.castIntToRawSize(1))
    )
    val transPtr: Ptr[Long] = fromRawPtr[Long](
      Intrinsics.stackalloc[Long](Intrinsics.castIntToRawSize(1))
    )
    permPtr(0) = 0L
    transPtr(0) = 0L
    if (!GC.getExplicitPinnedRegions(permPtr, transPtr)) None
    else Some(new ExplicitPinSnapshot(permPtr(0), transPtr(0)))
  }

  /** Immutable snapshot of cumulative mutator allocation-stall statistics since
   *  process start (separating thread on-CPU assist/spin time from off-CPU
   *  Young/Old GC wait and OS scheduler preemption).
   */
  final class AllocStallSnapshot(
      val stallCount: Long,
      val totalWallNanos: Long,
      val maxWallNanos: Long,
      val totalCpuNanos: Long,
      val youngWaitNanos: Long,
      val oldWaitNanos: Long,
      val assistNanos: Long,
      val timeoutCount: Long
  ) {
    def this(
        stallCount: Long,
        totalWallNanos: Long,
        maxWallNanos: Long,
        totalCpuNanos: Long,
        youngWaitNanos: Long,
        oldWaitNanos: Long,
        assistNanos: Long
    ) = this(
      stallCount,
      totalWallNanos,
      maxWallNanos,
      totalCpuNanos,
      youngWaitNanos,
      oldWaitNanos,
      assistNanos,
      0L
    )

    def totalOffCpuNanos: Long =
      if (totalWallNanos > totalCpuNanos) totalWallNanos - totalCpuNanos else 0L

    override def toString(): String =
      s"AllocStallSnapshot(count=$stallCount, totalWallNs=$totalWallNanos, " +
        s"maxWallNs=$maxWallNanos, totalCpuNs=$totalCpuNanos, " +
        s"youngWaitNs=$youngWaitNanos, oldWaitNs=$oldWaitNanos, " +
        s"assistNs=$assistNanos, timeouts=$timeoutCount)"
  }

  /** Queries cumulative mutator allocation-stall statistics, or `None` on
   *  collectors without allocation-stall accounting.
   */
  def allocStallSnapshot(): Option[AllocStallSnapshot] = {
    val fields: Ptr[Long] = fromRawPtr[Long](
      Intrinsics.stackalloc[Long](
        Intrinsics.castIntToRawSize(AllocStallFieldCount)
      )
    )
    if (!GC.getAllocStallSummary(fields, AllocStallFieldCount.toUSize)) None
    else
      Some(
        new AllocStallSnapshot(
          stallCount = fields(0),
          totalWallNanos = fields(1),
          maxWallNanos = fields(2),
          totalCpuNanos = fields(3),
          youngWaitNanos = fields(4),
          oldWaitNanos = fields(5),
          assistNanos = fields(6),
          timeoutCount = fields(7)
        )
      )
  }

  /** Lock-free heap memory pressure reading in permille (`0..1000`).
   *
   *  Under Helix GC, `0..899` covers normal/yellow operation and `900..1000`
   *  indicates Redline backpressure at the active heap ceiling. Returns `0` on
   *  collectors without pressure telemetry.
   */
  @inline def memoryPressurePermille(): Int =
    GC.getMemoryPressurePermille()

  /** Returns `true` when [[memoryPressurePermille]] is positive and at or above
   *  `thresholdPermille` (defaulting to [[RedlinePressurePermille]] = `900`).
   *  Designed for zero-allocation, lock-free admission control and tiered load
   *  shedding in latency-sensitive servers.
   */
  @inline def isMemoryRedline(
      thresholdPermille: Int = RedlinePressurePermille
  ): Boolean = {
    val pressure = GC.getMemoryPressurePermille()
    pressure > 0 && pressure >= thresholdPermille
  }

  /** Returns `true` when `error` is a recoverable allocation-stall timeout
   *  `OutOfMemoryError` thrown after exceeding `GC_HELIX_MAX_ALLOC_STALL_MS` or
   *  a thread/request allocation deadline, distinguishing single-request stall
   *  load-shedding from genuine heap-exhaustion `OutOfMemoryError`s.
   */
  @inline def isAllocStallTimeout(error: java.lang.Throwable): Boolean =
    OutOfMemory.isStallTimeout(error)

  /** Sets an absolute monotonic-clock allocation-stall deadline (in
   *  `System.nanoTime()` nanoseconds; `<= 0L` clears) on the current thread or
   *  mounted `VirtualThread`.
   */
  @inline def setAllocDeadlineNanos(deadlineMonoNanos: Long): Unit = {
    val clamped =
      if (deadlineMonoNanos <= 0L) 0.toULong
      else (deadlineMonoNanos & Long.MaxValue).toULong
    GC.setAllocDeadlineNanos(clamped)
  }

  /** Returns the current thread's or `VirtualThread`'s monotonic-clock
   *  allocation-stall deadline in nanoseconds (`0L` if none is armed).
   */
  @inline def getAllocDeadlineNanos(): Long =
    GC.getAllocDeadlineNanos().toLong

  /** Clears any request-scoped allocation-stall deadline on the current thread
   *  or `VirtualThread`.
   */
  @inline def clearAllocDeadline(): Unit =
    GC.setAllocDeadlineNanos(0.toULong)

  /** Arms a relative allocation-stall timeout of `timeoutNanos` from the
   *  current monotonic clock (`<= 0L` clears) and returns the armed deadline.
   */
  @inline def setAllocTimeoutNanos(timeoutNanos: Long): Long =
    if (timeoutNanos <= 0L) {
      GC.setAllocDeadlineNanos(0.toULong)
      0L
    } else {
      GC.setAllocTimeoutNanos(timeoutNanos.toULong).toLong
    }

  /** Executes `body` under a request-scoped allocation-stall deadline tightened
   *  to `min(existingDeadline, now + timeout)`. If an uncaught allocation-stall
   *  timeout `OutOfMemoryError` escapes `body`, keeps the deadline disarmed
   *  across outer stack unwinding so outer `catch`/`finally` cleanup never
   *  double-faults.
   */
  def withAllocTimeout[T](timeout: FiniteDuration)(body: => T): T = {
    val nanos = timeout.toNanos
    if (nanos <= 0L) body
    else withAllocTimeoutNanos(nanos)(body)
  }

  /** Nanosecond overload of [[withAllocTimeout]] avoiding `FiniteDuration`
   *  allocation on hot RPC filter paths.
   */
  def withAllocTimeoutNanos[T](timeoutNanos: Long)(body: => T): T = {
    if (timeoutNanos <= 0L) return body
    val prev = GC.getAllocDeadlineNanos()
    val armed = GC.setAllocTimeoutNanos(timeoutNanos.toULong)
    if (prev != 0.toULong && (armed == 0.toULong || prev < armed)) {
      GC.setAllocDeadlineNanos(prev)
    }
    var escapingTimeout = false
    try {
      body
    } catch {
      case e: OutOfMemoryError if isAllocStallTimeout(e) =>
        escapingTimeout = true
        throw e
    } finally {
      if (escapingTimeout) {
        GC.setAllocDeadlineNanos(0.toULong)
      } else {
        GC.setAllocDeadlineNanos(prev)
      }
    }
  }

  /** Marks or unmarks the current thread (or `VirtualThread`) as exempt from
   *  allocation-stall timeouts (intended for I/O event loops, heartbeats, and
   *  critical daemon threads).
   */
  @inline def setThreadAllocStallExempt(exempt: Boolean): Unit =
    GC.setAllocStallExempt(exempt)

  /** Returns `true` if the current thread (or `VirtualThread`) is explicitly
   *  exempt from allocation-stall timeouts.
   */
  @inline def isThreadAllocStallExempt(): Boolean =
    GC.isAllocStallExempt()

  /** Executes `body` with allocation-stall timeouts temporarily exempted on the
   *  current thread or `VirtualThread`.
   */
  def withAllocStallExempt[T](body: => T): T = {
    val prev = GC.isAllocStallExempt()
    if (prev) body
    else {
      GC.setAllocStallExempt(true)
      try body
      finally GC.setAllocStallExempt(false)
    }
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

  /** Captures a point-in-time snapshot of native memory footprint across GC
   *  heap physical page states, mapped metadata, internal buffers, zones, C
   *  allocator usage, and OS process RSS. Returns `None` on collectors that do
   *  not expose native memory footprint accounting.
   */
  def nativeMemorySnapshot(): Option[NativeMemorySnapshot] = {
    val fields: Ptr[Long] = fromRawPtr[Long](
      Intrinsics.stackalloc[Long](
        Intrinsics.castIntToRawSize(NativeMemoryFieldCount)
      )
    )
    var i = 0
    while (i < NativeMemoryFieldCount) {
      fields(i) = -1L
      i += 1
    }
    if (!GC.getNativeMemorySummary(fields, NativeMemoryFieldCount.toUSize)) {
      return None
    }
    Some(
      new NativeMemorySnapshot(
        heapReservedBytes = fields(0),
        heapCommittedBytes = fields(1),
        heapUsedBytes = fields(2),
        heapFreeDirtyBytes = fields(3),
        heapFreeMuzzyBytes = fields(4),
        heapFreeCleanBytes = fields(5),
        metaRegionTableBytes = fields(6),
        metaCardTableBytes = fields(7),
        metaBitmapBytes = fields(8),
        metaRSetBytes = fields(9),
        metaOtherBytes = fields(10),
        runtimeBuffersCurrentBytes = fields(11),
        runtimeBuffersPeakBytes = fields(12),
        diagnosticsCurrentBytes = fields(13),
        diagnosticsPeakBytes = fields(14),
        zoneCount = fields(15),
        zoneClaimedBytes = fields(16),
        zoneReservedBytes = fields(17),
        libcMallocUsedBytes = fields(18),
        libcMallocCommittedBytes = fields(19),
        processCurrentRssBytes = fields(20),
        processPeakRssBytes = fields(21),
        threadStackBytes = fields(22),
        otherNativeBytes = fields(23)
      )
    )
  }

  /** Formats a human-readable native memory footprint report, or `""` on
   *  collectors without native memory footprint accounting.
   */
  def formatNativeMemoryReport(): String =
    formatNativeMemoryReport(DefaultMaxReportBytes)

  /** Formats a human-readable native memory footprint report capped at
   *  `maxReportBytes` bytes, or `""` when unsupported. The native formatter
   *  performs no managed-heap allocations; this Scala wrapper allocates a
   *  temporary native `Zone` buffer and the returned `String`.
   */
  def formatNativeMemoryReport(maxReportBytes: Int): String = {
    if (maxReportBytes <= 1) return ""
    Zone.acquire { implicit z =>
      val cap = maxReportBytes.toUSize
      val outBuf: CString = z.alloc(cap)
      outBuf(0) = 0.toByte
      outBuf(maxReportBytes - 1) = 0.toByte
      val written = GC.formatNativeMemorySummary(outBuf, cap)
      outBuf(maxReportBytes - 1) = 0.toByte
      if (written == 0.toUSize) "" else fromCString(outBuf)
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

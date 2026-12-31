package java.nio

import java.lang.ref.Cleaner
import java.util.concurrent.atomic.{AtomicBoolean, AtomicLong}

import scala.scalanative.libc.stdlib
import scala.scalanative.meta.LinktimeInfo
import scala.scalanative.runtime.{GC, NativeMemory, fromRawPtr, toRawPtr}
import scala.scalanative.unsafe._
import scala.scalanative.unsigned._

/** Off-heap direct buffer allocation, `MaxDirectMemorySize` reservation ledger,
 *  automatic page-alignment (`io_uring` / `O_DIRECT` ready), and idempotent
 *  `Cleaner` / deterministic release lifecycle shared across all Scala Native
 *  GCs (Helix, Commix, Immix, Boehm, None).
 *
 *  Concurrency & Virtual-Thread contract:
 *    - Fast-path reservation uses a single unconditional hardware fetch-add
 *      (`addAndGet`) with immediate rollback on overshoot (zero CAS retry loops
 *      under contention, zero monitors, zero carrier pinning for Virtual
 *      Threads).
 *    - Quota exhaustion first purges idle off-heap page-store slices back to
 *      the OS, then triggers `System.gc()` (sub-ms concurrent coalesced Old GC
 *      on Helix) with bounded exponential `Thread.sleep` backoff (unmounting
 *      Virtual Threads cleanly) before throwing `OutOfMemoryError`.
 *    - Every owned `PointerByteBuffer` and every derived slice, duplicate, or
 *      typed view retains a strong reference to its `DirectMemoryAllocation`
 *      owner so off-heap storage cannot be freed while any view is reachable.
 */
private[nio] final class DirectMemoryAllocation(
    val ptr: Ptr[Byte],
    val capacity: Int,
    val alignment: Int
) {
  private val freed = new AtomicBoolean(false)

  /** Standalone cleanup action that does NOT capture `this`, allowing GC to
   *  collect the `DirectMemoryAllocation` handle once unreachable.
   */
  private[nio] val cleanupAction: Runnable =
    new DirectMemory.Deallocator(ptr, capacity, alignment, freed)

  /** Idempotently releases the backing off-heap allocation exactly once.
   *  Returns `true` iff this invocation performed the free.
   */
  def deallocateOnce(): Boolean =
    DirectMemory.deallocateOnce(ptr, capacity, alignment, freed)
}

private[nio] object DirectMemory {
  private final val MaxBackoffSleeps = 9 // 1 + 2 + ... + 256 = 511 ms max

  // Headroom below `Long.MaxValue` so concurrent `addAndGet(cap)` (`cap <= 2 GiB`)
  // can never overflow signed 64-bit arithmetic before overshoot rollback.
  private final val MaxSafeLimit: Long = Long.MaxValue - (1L << 32)

  private val reservedBytes = new AtomicLong(0L)

  // Optional test hook (`0L` = disabled, use resolved limit).
  @volatile private[nio] var testLimitOverride: Long = 0L

  private lazy val defaultMaxDirectMemory: Long = resolveMaxDirectMemory()

  private lazy val pageSizeBytes: Int = {
    val raw = NativeMemory.directMemoryPageSize()
    val ps =
      if (LinktimeInfo.is32BitPlatform) (raw.toInt & 0x7fffffff)
      else {
        val l = raw.toLong
        if (l >= 4096L && l <= (1L << 24)) l.toInt else 4096
      }
    if (ps >= 4096 && (ps & (ps - 1)) == 0) ps else 4096
  }

  // Page-aligned non-null sentinel allocated outside DirectPageStore so
  // `ByteBuffer.allocateDirect(0)` commits 0 DirectPageStore slices and
  // leaves `BufferPoolMXBean("direct")` at 0 bytes used.
  private lazy val zeroSentinel: Ptr[Byte] = {
    val ps = pageSizeBytes.toLong
    val raw = stdlib.calloc(1.toUSize, (ps * 2L).toUSize)
    if (raw == null)
      throw new OutOfMemoryError(
        "Cannot allocate direct buffer zero-length sentinel"
      )
    val addr = raw.toLong
    val alignedAddr = (addr + ps - 1L) & ~(ps - 1L)
    fromRawPtr[Byte](
      scala.scalanative.runtime.Intrinsics.castLongToRawPtr(alignedAddr)
    )
  }

  // Lazy so programs that never allocate direct buffers spawn zero cleaner
  // threads; skipped under GC.none where weak references are unsupported.
  private lazy val cleaner: Cleaner = Cleaner.create()

  private[nio] final class Deallocator(
      ptr: Ptr[Byte],
      capacity: Int,
      alignment: Int,
      freed: AtomicBoolean
  ) extends Runnable {
    override def run(): Unit = {
      deallocateOnce(ptr, capacity, alignment, freed)
    }
  }

  private[nio] def deallocateOnce(
      ptr: Ptr[Byte],
      capacity: Int,
      alignment: Int,
      freed: AtomicBoolean
  ): Boolean = {
    if (freed.compareAndSet(false, true)) {
      val capLong = capacity.toLong
      NativeMemory.directMemoryFreeAligned(
        ptr,
        capacity.toUSize,
        alignment.toUSize
      )
      unreserveMemory(capacity)
      NativeMemory.directMemoryStatsAdd(-1L, -capLong, -capLong)
      GC.addMemoryPressure(-capLong)
      true
    } else false
  }

  def maxDirectMemory(): Long = {
    val ov = testLimitOverride
    if (ov > 0L) Math.min(ov, MaxSafeLimit) else defaultMaxDirectMemory
  }

  def reservedDirectMemory(): Long = {
    val v = reservedBytes.get()
    if (v > 0L) v else 0L
  }

  private final class ZeroAlignedDeallocator(
      ptr: Ptr[Byte],
      alignment: Int,
      freed: AtomicBoolean
  ) extends Runnable {
    override def run(): Unit = {
      if (freed.compareAndSet(false, true)) {
        NativeMemory.directMemoryFreeAligned(ptr, 1.toUSize, alignment.toUSize)
      }
    }
  }

  def allocate(capacity: Int, requestedAlignment: Int): ByteBuffer = {
    if (capacity < 0)
      throw new IllegalArgumentException(s"Negative capacity: $capacity")
    if (requestedAlignment < 0 ||
        (requestedAlignment > 0 &&
        (requestedAlignment & (requestedAlignment - 1)) != 0))
      throw new IllegalArgumentException(
        s"Alignment must be 0 or a positive power of two: $requestedAlignment"
      )
    if (capacity == 0) {
      if (requestedAlignment == 0 || requestedAlignment <= pageSizeBytes) {
        return PointerByteBuffer.wrapOwned(zeroSentinel, 0, null)
      }
      val ptr0 =
        NativeMemory.directMemoryAllocAligned(
          1.toUSize,
          requestedAlignment.toUSize
        )
      if (ptr0 == null)
        throw new OutOfMemoryError(
          s"Cannot allocate 0-byte direct buffer with alignment $requestedAlignment"
        )
      val freed0 = new AtomicBoolean(false)
      val owner0 = new Object()
      try {
        if (LinktimeInfo.isWeakReferenceSupported) {
          cleaner.register(
            owner0,
            new ZeroAlignedDeallocator(ptr0, requestedAlignment, freed0)
          )
        }
        return PointerByteBuffer.wrapOwned(ptr0, 0, owner0)
      } catch {
        case t: Throwable =>
          if (freed0.compareAndSet(false, true)) {
            NativeMemory.directMemoryFreeAligned(
              ptr0,
              1.toUSize,
              requestedAlignment.toUSize
            )
          }
          throw t
      }
    }

    val alignment = selectAlignment(capacity, requestedAlignment)
    reserveMemory(capacity)

    var ptr =
      NativeMemory.directMemoryAllocAligned(capacity.toUSize, alignment.toUSize)
    if (ptr == null) {
      NativeMemory.directMemoryPurgeIdle(true)
      ptr = NativeMemory.directMemoryAllocAligned(
        capacity.toUSize,
        alignment.toUSize
      )
    }
    if (ptr == null) {
      unreserveMemory(capacity)
      throw new OutOfMemoryError(
        s"Cannot allocate $capacity bytes of direct buffer memory"
      )
    }

    val capLong = capacity.toLong
    NativeMemory.directMemoryStatsAdd(1L, capLong, capLong)
    GC.addMemoryPressure(capLong)

    var alloc: DirectMemoryAllocation = null
    try {
      alloc = new DirectMemoryAllocation(ptr, capacity, alignment)
      if (LinktimeInfo.isWeakReferenceSupported) {
        cleaner.register(alloc, alloc.cleanupAction)
      }
      PointerByteBuffer.wrapOwned(ptr, capacity, alloc)
    } catch {
      case t: Throwable =>
        if (alloc != null) {
          alloc.deallocateOnce()
        } else {
          NativeMemory.directMemoryFreeAligned(
            ptr,
            capacity.toUSize,
            alignment.toUSize
          )
          unreserveMemory(capacity)
          NativeMemory.directMemoryStatsAdd(-1L, -capLong, -capLong)
          GC.addMemoryPressure(-capLong)
        }
        throw t
    }
  }

  def freeDirect(buffer: ByteBuffer): Boolean = {
    if (buffer == null) false
    else
      buffer._owner match {
        case alloc: DirectMemoryAllocation => alloc.deallocateOnce()
        case _                             => false
      }
  }

  private def selectAlignment(capacity: Int, requestedAlignment: Int): Int = {
    if (requestedAlignment > 0) requestedAlignment
    else {
      val ps = pageSizeBytes
      if (capacity >= ps) ps else 0
    }
  }

  // Single-instruction hardware fetch-add reservation (ARM64 LSE `ldaddal` /
  // x86 `lock xadd`) avoiding CAS retry storms under multi-core load.
  private def tryReserve(cap: Long, limit: Long): Boolean = {
    if (cap > limit) return false
    val after = reservedBytes.addAndGet(cap)
    if (after <= limit && after >= cap) true
    else {
      reservedBytes.addAndGet(-cap)
      false
    }
  }

  private def reserveMemory(capacity: Int): Unit = {
    val cap = capacity.toLong
    val limit = maxDirectMemory()
    if (tryReserve(cap, limit)) return

    // Stage 1: immediately purge all idle cached off-heap page-store slices
    // back to the OS before resorting to GC/backoff.
    NativeMemory.directMemoryPurgeIdle(true)
    if (tryReserve(cap, maxDirectMemory())) return

    if (!LinktimeInfo.isWeakReferenceSupported) {
      throw new OutOfMemoryError(
        s"Cannot reserve $capacity bytes of direct buffer memory (allocated: ${reservedDirectMemory()}, limit: $limit)"
      )
    }

    // Stage 2: trigger concurrent/coalesced GC and retry with bounded
    // Virtual-Thread-friendly backoff while Cleaner releases dead buffers.
    var interrupted = false
    var sleepMs = 1L
    var attempt = 0
    try {
      while (attempt < MaxBackoffSleeps) {
        if (attempt == 0 || attempt == 2 || attempt == 4) {
          System.gc()
          NativeMemory.directMemoryPurgeIdle(true)
          if (tryReserve(cap, maxDirectMemory())) return
        }
        try Thread.sleep(sleepMs)
        catch { case _: InterruptedException => interrupted = true }
        if (tryReserve(cap, maxDirectMemory())) return
        sleepMs <<= 1
        attempt += 1
      }
    } finally {
      if (interrupted) Thread.currentThread().interrupt()
    }

    val finalLimit = maxDirectMemory()
    if (tryReserve(cap, finalLimit)) return
    throw new OutOfMemoryError(
      s"Cannot reserve $capacity bytes of direct buffer memory (allocated: ${reservedDirectMemory()}, limit: $finalLimit)"
    )
  }

  private def unreserveMemory(capacity: Int): Unit = {
    reservedBytes.addAndGet(-capacity.toLong)
    ()
  }

  private def resolveMaxDirectMemory(): Long = {
    val envVal = parseSizeBytes(System.getenv("GC_MAX_DIRECT_MEMORY_SIZE"))
    if (envVal > 0L) return Math.min(envVal, MaxSafeLimit)

    val propVal = parseSizeBytes(
      System.getProperty("sun.nio.MaxDirectMemorySize")
    )
    if (propVal > 0L) return Math.min(propVal, MaxSafeLimit)

    val raw = GC.getMaxDirectMemorySize()
    val bytes =
      if (LinktimeInfo.is32BitPlatform) (raw.toInt & 0xffffffffL)
      else {
        val l = raw.toLong
        if (l < 0L) MaxSafeLimit else l
      }
    val resolved = if (bytes > 0L) bytes else 64L * 1024L * 1024L
    Math.min(resolved, MaxSafeLimit)
  }

  private[nio] def parseSizeBytes(raw: String): Long = {
    if (raw == null) return -1L
    val s = raw.trim
    if (s.isEmpty) return -1L
    if (s.equalsIgnoreCase("unlimited")) return MaxSafeLimit
    val last = s.charAt(s.length - 1)
    val (numPart, shift) = last match {
      case 'k' | 'K' => (s.substring(0, s.length - 1), 10)
      case 'm' | 'M' => (s.substring(0, s.length - 1), 20)
      case 'g' | 'G' => (s.substring(0, s.length - 1), 30)
      case 't' | 'T' => (s.substring(0, s.length - 1), 40)
      case _         => (s, 0)
    }
    if (numPart.isEmpty || numPart.charAt(0) < '0' || numPart.charAt(0) > '9')
      return -1L
    val parsed =
      try java.lang.Long.parseLong(numPart)
      catch { case _: NumberFormatException => return -1L }
    if (parsed <= 0L) return -1L
    if (shift == 0) Math.min(parsed, MaxSafeLimit)
    else if (parsed > (MaxSafeLimit >> shift)) MaxSafeLimit
    else parsed << shift
  }
}

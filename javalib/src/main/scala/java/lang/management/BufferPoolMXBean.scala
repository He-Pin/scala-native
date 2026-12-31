package java.lang.management

import java.util.{Arrays, Collections}

import scala.scalanative.runtime.NativeMemory
import scala.scalanative.unsafe._

/** A pool of memory outside the heap. Scala Native exposes `"zone"` (the memory
 *  of [[scala.scalanative.unsafe.Zone]]s) and `"direct"` (off-heap
 *  `ByteBuffer.allocateDirect` / `PointerBuffer.allocateDirectAligned`
 *  buffers).
 */
trait BufferPoolMXBean {

  /** The name of the pool. */
  def getName(): String

  /** The number of active buffers or open zones in the pool. */
  def getCount(): Long

  /** The bytes claimed by active buffers or open zones. */
  def getTotalCapacity(): Long

  /** The bytes the pool holds, including memory kept for reuse. */
  def getMemoryUsed(): Long
}

object BufferPoolMXBean {
  private[management] lazy val all: java.util.List[BufferPoolMXBean] =
    Collections.unmodifiableList(
      Arrays.asList(Array[BufferPoolMXBean](Zones, Direct))
    )

  private object Zones extends BufferPoolMXBean {
    def getName(): String = "zone"
    def getCount(): Long = stat(0)
    def getTotalCapacity(): Long = stat(1)
    def getMemoryUsed(): Long = stat(2)

    private def stat(index: Int): Long = {
      val stats = stackalloc[Long](3)
      NativeMemory.zoneStats(stats)
      stats(index)
    }
  }

  private object Direct extends BufferPoolMXBean {
    def getName(): String = "direct"
    def getCount(): Long = stat(0)
    def getTotalCapacity(): Long = stat(1)
    def getMemoryUsed(): Long = stat(2)

    private def stat(index: Int): Long = {
      val stats = stackalloc[Long](3)
      NativeMemory.directMemoryStats(stats)
      stats(index)
    }
  }
}

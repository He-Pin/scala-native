package org.scalanative.testsuite.javalib.lang.management

import java.lang.management.{BufferPoolMXBean, ManagementFactory}
import java.nio.ByteBuffer

import org.junit.Assert._
import org.junit.Test

import scala.scalanative.libc.stdlib
import scala.scalanative.memory.PointerBuffer
import scala.scalanative.memory.PointerBufferOps._
import scala.scalanative.runtime.NativeMemory
import scala.scalanative.unsafe._
import scala.scalanative.unsigned._

class NativeMemoryTest {
  // Keeps the allocation from being optimized away
  @volatile private var sink: Ptr[Byte] = _

  private def bufferPool(name: String): BufferPoolMXBean = {
    val pools = ManagementFactory.getPlatformMXBeans(classOf[BufferPoolMXBean])
    var i = 0
    val names = new java.lang.StringBuilder()
    while (i < pools.size()) {
      val p = pools.get(i)
      if (p.getName() == name) return p
      if (i > 0) names.append(", ")
      names.append(p.getName())
      i += 1
    }
    throw new AssertionError(s"Missing BufferPoolMXBean '$name' in [$names]")
  }

  @Test def zonesAreCounted(): Unit = {
    val pool = bufferPool("zone")
    val count = pool.getCount()
    val capacity = pool.getTotalCapacity()
    Zone.acquire { implicit z =>
      alloc[Byte](16)
      alloc[Byte](64 * 1024) // large, malloc'ed
      assertEquals(count + 1, pool.getCount())
      assertTrue(pool.getTotalCapacity() >= capacity + 64 * 1024 + 16)
      assertTrue(pool.getMemoryUsed() >= pool.getTotalCapacity())
    }
    assertEquals(count, pool.getCount())
    assertEquals(capacity, pool.getTotalCapacity())
  }

  @Test def directBuffersAreCountedAlignedAndDeterministicallyFreed(): Unit = {
    val pool = bufferPool("direct")
    val beforeCount = pool.getCount()
    val beforeCap = pool.getTotalCapacity()
    val beforeReserved = PointerBuffer.reservedDirectMemory()
    assertTrue(PointerBuffer.maxDirectMemory() > 0L)

    val pageSize = NativeMemory.directMemoryPageSize().toInt
    val cap = Math.max(pageSize, 16384)
    val buf = ByteBuffer.allocateDirect(cap)
    assertTrue(buf.isDirect())
    assertFalse(buf.hasArray())
    assertTrue(buf.hasPointer())
    assertEquals(0L, buf.pointer().toLong & (pageSize.toLong - 1L))
    // Zero-initialized contract.
    assertEquals(0.toByte, buf.get(0))
    assertEquals(0.toByte, buf.get(cap - 1))

    // Derived slice and typed view remain direct and usable.
    buf.putInt(0, 0x12345678)
    val slice = buf.slice(0, 16)
    assertTrue(slice.isDirect())
    assertTrue(slice.hasPointer())
    assertEquals(0x12345678, slice.getInt(0))
    assertEquals(0x12345678, buf.asIntBuffer().get(0))

    assertTrue(pool.getCount() >= beforeCount + 1L)
    assertTrue(pool.getTotalCapacity() >= beforeCap + cap.toLong)
    assertTrue(
      PointerBuffer.reservedDirectMemory() >= beforeReserved + cap.toLong
    )

    // Deterministic idempotent release frees exactly once (including via slice).
    assertTrue(PointerBuffer.freeDirect(slice))
    assertFalse(PointerBuffer.freeDirect(buf))
    assertFalse(PointerBuffer.freeDirect(ByteBuffer.allocate(64)))

    // Custom high alignment (64 KiB) via PointerBuffer.allocateDirectAligned.
    val aligned = PointerBuffer.allocateDirectAligned(4096, 65536)
    assertTrue(aligned.isDirect())
    assertTrue(aligned.hasPointer())
    assertEquals(0L, aligned.pointer().toLong & 65535L)
    assertTrue(PointerBuffer.freeDirect(aligned))
  }

  @Test def nonHeapUsageCountsMalloc(): Unit = {
    val bean = ManagementFactory.getMemoryMXBean()
    val before = bean.getNonHeapMemoryUsage()
    if (before.getUsed() >= 0) { // known for this C allocator
      assertTrue(before.getUsed() <= before.getCommitted())
      val size = 16 * 1024 * 1024
      sink = stdlib.malloc(size.toUSize)
      try {
        val during = bean.getNonHeapMemoryUsage().getUsed()
        assertTrue(
          s"${before.getUsed()} -> $during",
          during >= before.getUsed() + size / 2
        )
      } finally stdlib.free(sink)
    }
  }
}

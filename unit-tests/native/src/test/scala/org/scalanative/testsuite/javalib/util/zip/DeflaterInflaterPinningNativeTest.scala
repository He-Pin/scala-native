package org.scalanative.testsuite.javalib.util.zip

import java.io.{ByteArrayInputStream, ByteArrayOutputStream}
import java.util.concurrent.atomic.AtomicBoolean
import java.util.zip._

import org.junit.Assert._
import org.junit.Test

import scala.scalanative.meta.LinktimeInfo
import scala.scalanative.runtime.GCDiagnostics

class DeflaterInflaterPinningNativeTest {

  private def gzipRoundTrip(payload: Array[Byte]): Array[Byte] = {
    val bos = new ByteArrayOutputStream()
    val gos = new GZIPOutputStream(bos)
    try {
      gos.write(payload)
      gos.finish()
    } finally {
      gos.close()
    }
    val compressed = bos.toByteArray()
    val gis = new GZIPInputStream(new ByteArrayInputStream(compressed))
    try {
      val out = new ByteArrayOutputStream()
      val chunk = new Array[Byte](256)
      var n = gis.read(chunk)
      while (n >= 0) {
        out.write(chunk, 0, n)
        n = gis.read(chunk)
      }
      out.toByteArray()
    } finally {
      gis.close()
    }
  }

  @Test def gzipAndZipDoNotPermanentlyPinRegionsUnderHelixGC(): Unit = {
    // Warm up companion initialization before baseline pin snapshot.
    val warmup = Array.tabulate[Byte](64)(i => i.toByte)
    assertArrayEquals(warmup, gzipRoundTrip(warmup))

    // Exercise small, medium, and large payloads across GZIPOutputStream,
    // GZIPInputStream, Deflater, and Inflater while forcing frequent Young/Old
    // GC evacuation (including concurrent background allocation pressure when
    // multithreading is enabled). Start the helper thread BEFORE capturing
    // `beforePins` so this test isolates Deflater/Inflater pinning from thread
    // creation.
    val stopAlloc = new AtomicBoolean(false)
    val bgAllocator: Thread =
      if (LinktimeInfo.isMultithreadingEnabled) {
        val t = new Thread(() => {
          var sink: AnyRef = null
          while (!stopAlloc.get()) {
            val tmp = new Array[Byte](1024)
            tmp(0) = 1.toByte
            sink = tmp
          }
          if (sink == null) throw new AssertionError("unreachable")
        })
        t.setDaemon(true)
        t.start()
        t
      } else null

    System.gc()
    val beforePins = GCDiagnostics.explicitPinnedRegions()

    try {
      // 1) 1,200 gzip requests spanning tiny, medium, and 64 KiB payloads.
      var i = 0
      while (i < 1200) {
        val size =
          if ((i & 63) == 0) 65536
          else if ((i & 7) == 0) 4096
          else (i & 255) + 1
        val payload =
          Array.tabulate[Byte](size)(j => ((i + j * 13) & 0xff).toByte)
        val roundTripped = gzipRoundTrip(payload)
        assertEquals(size, roundTripped.length)
        assertEquals(payload(0), roundTripped(0))
        assertEquals(payload(size - 1), roundTripped(size - 1))
        if ((i % 200) == 199) {
          System.gc()
        }
        i += 1
      }

      // 2) Verify unclosed Deflater/Inflater instances do not leak transient or
      // permanent pins even if callers omit end(). Keep references strictly
      // scoped and call end() on a second batch to avoid leaking C z_stream.
      var k = 0
      while (k < 64) {
        val d = new Deflater()
        val inf = new Inflater()
        val src = Array.tabulate[Byte](1024)(j => ((k + j) & 0xff).toByte)
        val out = new Array[Byte](2048)
        d.setInput(src, 0, src.length)
        d.finish()
        val clen = d.deflate(out, 0, out.length)
        assertTrue(d.finished())
        inf.setInput(out, 0, clen)
        val dec = new Array[Byte](1024)
        val dlen = inf.inflate(dec, 0, dec.length)
        assertTrue(inf.finished())
        assertEquals(src.length, dlen)
        assertArrayEquals(src, dec)
        // Check mid-loop before calling end(): transient pin count must already
        // be zero once deflate/inflate returned!
        GCDiagnostics.explicitPinnedRegions().foreach { snap =>
          assertEquals(
            s"Expected zero leaked transient pinned regions before end(), got $snap",
            0L,
            snap.transientRegions
          )
        }
        d.end()
        inf.end()
        k += 1
      }
    } finally {
      stopAlloc.set(true)
      if (bgAllocator != null) {
        bgAllocator.join(5000L)
      }
    }

    System.gc()
    val afterPins = GCDiagnostics.explicitPinnedRegions()
    if (LinktimeInfo.gc.isHelix) {
      assertTrue(
        "Helix GC must report explicitPinnedRegions",
        beforePins.isDefined && afterPins.isDefined
      )
      val before = beforePins.get
      val after = afterPins.get
      assertEquals(
        s"Transient scoped pins must return to 0 after gzip workload: $after",
        0L,
        after.transientRegions
      )
      assertTrue(
        s"Deflater/Inflater must not permanently pin regions (before=$before, after=$after)",
        after.permanentRegions <= before.permanentRegions
      )
    }
  }
}

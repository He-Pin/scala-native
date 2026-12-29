package org.scalanative.testsuite.javalib.util.zip

import java.io.ByteArrayOutputStream
import java.util.zip._

import org.junit.Assert._
import org.junit.Test

class DeflaterTest {

  @Test def syncFlushMakesInputAvailableBeforeFinish(): Unit =
    checkFlush(Deflater.SYNC_FLUSH)

  @Test def fullFlushMakesInputAvailableBeforeFinish(): Unit =
    checkFlush(Deflater.FULL_FLUSH)

  private def checkFlush(flush: Int): Unit = {
    val deflater = new Deflater()
    val inflater = new Inflater()
    val compressed = new Array[Byte](512)
    val decoded = new Array[Byte](512)
    try {
      for (text <- Seq("first message", "second message")) {
        val input = text.getBytes("UTF-8")
        deflater.setInput(input)
        val size = deflater.deflate(compressed, 0, compressed.length, flush)
        inflater.setInput(compressed, 0, size)
        assertEquals(input.length, inflater.inflate(decoded))
        assertArrayEquals(input, decoded.take(input.length))
        assertTrue(deflater.needsInput())
        assertFalse(deflater.finished())
        assertFalse(inflater.finished())
      }
    } finally {
      deflater.end()
      inflater.end()
    }
  }

  @Test def finishTakesPrecedenceOverExplicitFlushMode(): Unit = {
    for (flush <- Seq(
          Deflater.NO_FLUSH,
          Deflater.SYNC_FLUSH,
          Deflater.FULL_FLUSH
        )) {
      val deflater = new Deflater()
      val inflater = new Inflater()
      try {
        val input = "finished message".getBytes("UTF-8")
        val compressed = new Array[Byte](512)
        val decoded = new Array[Byte](512)
        deflater.setInput(input)
        deflater.finish()
        val size = deflater.deflate(compressed, 0, compressed.length, flush)
        assertTrue(deflater.finished())
        inflater.setInput(compressed, 0, size)
        assertEquals(input.length, inflater.inflate(decoded))
        assertArrayEquals(input, decoded.take(input.length))
        assertTrue(inflater.finished())
      } finally {
        deflater.end()
        inflater.end()
      }
    }
  }

  @Test def deflaterSetInputDoesNotThrowAnException(): Unit = {
    val deflater = new Deflater()
    val bytes = Array[Byte](1, 2, 3)
    deflater.setInput(bytes, 0, 3)
  }

  @Test def deflaterNeedsInputRightAfterBeingCreated(): Unit = {
    val deflater = new Deflater()
    assertTrue(deflater.needsInput())
  }

  @Test def deflaterDoesNotNeedInputAfterInputHasBeenSet(): Unit = {
    val deflater = new Deflater()
    val bytes = Array[Byte](1, 2, 3)
    assertTrue(deflater.needsInput())
    deflater.setInput(bytes)
    assertTrue(!deflater.needsInput())
  }

  @Test def deflaterCanDeflateByteArraysWithDefaultCompressionLevel(): Unit = {
    val bytes = Array.fill[Byte](1024)(1)
    val expected = Array[Byte](120, -100, 99, 100, 28, 5, -93, 96, 20, -116, 84,
      0, 0, 6, 120, 4, 1)
    val deflater = new Deflater()
    val bos = new ByteArrayOutputStream()
    deflater.setInput(bytes)
    deflater.finish()

    val buf = new Array[Byte](1024)
    while (!deflater.finished()) {
      val count = deflater.deflate(buf)
      bos.write(buf, 0, count)
    }
    val compressed = bos.toByteArray()

    assertTrue(compressed.length == expected.length)
    compressed.zip(expected).foreach {
      case (a, b) => assertTrue(a == b)
    }
  }

  @Test def deflaterCanDeflateWithBestCompressionLevel(): Unit = {
    val bytes = Array.fill[Byte](1024)(1)
    val expected = Array[Byte](120, -38, 99, 100, 28, 5, -93, 96, 20, -116, 84,
      0, 0, 6, 120, 4, 1)
    val deflater = new Deflater(Deflater.BEST_COMPRESSION)
    val bos = new ByteArrayOutputStream()
    deflater.setInput(bytes)
    deflater.finish()

    val buf = new Array[Byte](1024)
    var h = 0
    while (!deflater.finished()) {
      val count = deflater.deflate(buf)
      bos.write(buf, 0, count)
      h += 1
    }
    val compressed = bos.toByteArray()

    assertTrue(compressed.length == expected.length)
    compressed.zip(expected).foreach {
      case (a, b) => assertTrue(a == b)
    }
  }

  @Test def deflaterCanDeflateGivenBufferSmallerThanTotalAmountOfData()
      : Unit = {
    val bytes = Array.fill[Byte](1024)(1)
    val expected = Array[Byte](120, -100, 99, 100, 28, 5, -93, 96, 20, -116, 84,
      0, 0, 6, 120, 4, 1)
    val deflater = new Deflater()
    val bos = new ByteArrayOutputStream()
    deflater.setInput(bytes)
    deflater.finish()

    val buf = new Array[Byte](5)
    var h = 0
    while (!deflater.finished()) {
      val count = deflater.deflate(buf)
      bos.write(buf, 0, count)
      h += 1
    }
    val compressed = bos.toByteArray()

    assertTrue(compressed.length == expected.length)
    compressed.zip(expected).foreach {
      case (a, b) => assertTrue(a == b)
    }
  }

  @Test def multipleSetInputResetIdempotentEndAndPartialFinish(): Unit = {
    val deflater = new Deflater()
    val inflater = new Inflater()
    try {
      // Round 1: multiple setInput chunks with non-zero offsets, overwriting an
      // empty slice, empty Array[Byte](0), and zero-length tail slice
      // (off == buf.length, nbytes == 0), then Z_FINISH with a tiny 7-byte
      // output buffer to force multiple partial deflate calls while inRead is
      // frozen under Z_FINISH.
      val chunk1Padded =
        (Array.fill[Byte](13)(0x55.toByte) ++
          Array.tabulate[Byte](1500)(i => ((i * 31) & 0xff).toByte) ++
          Array.fill[Byte](11)(0xaa.toByte))
      val chunk2Padded =
        (Array.fill[Byte](7)(0x11.toByte) ++
          Array.tabulate[Byte](2300)(i => ((i * 17 + 3) & 0xff).toByte) ++
          Array.fill[Byte](9)(0x22.toByte))
      val expectedRound1 =
        chunk1Padded.slice(13, 13 + 1500) ++ chunk2Padded.slice(7, 7 + 2300)

      val compressedBos = new ByteArrayOutputStream()
      val tinyOut = new Array[Byte](7)

      // Empty array and zero-length slice at end of array.
      deflater.setInput(new Array[Byte](0))
      assertEquals(0, deflater.deflate(new Array[Byte](0)))
      deflater.setInput(chunk1Padded, chunk1Padded.length, 0)
      assertEquals(0, deflater.deflate(tinyOut, tinyOut.length, 0))

      // Overwrite unconsumed input buffer before consuming it.
      deflater.setInput(Array.fill[Byte](64)(9.toByte))
      deflater.setInput(chunk1Padded, 13, 1500)
      while (!deflater.needsInput()) {
        System.gc()
        val n = deflater.deflate(tinyOut, 0, tinyOut.length)
        if (n > 0) compressedBos.write(tinyOut, 0, n)
      }

      // Second chunk finished with tiny output buffer across multiple Z_FINISH
      // deflate calls and GC cycles in between.
      deflater.setInput(chunk2Padded, 7, 2300)
      deflater.finish()
      while (!deflater.finished()) {
        System.gc()
        val n = deflater.deflate(tinyOut, 0, tinyOut.length)
        if (n > 0) compressedBos.write(tinyOut, 0, n)
      }
      val compressed1 = compressedBos.toByteArray()

      // Inflate from a padded non-zero-offset buffer into a tiny output slice,
      // forcing multiple partial inflate calls with GC in between.
      val compPadded =
        Array.fill[Byte](19)(0x7f.toByte) ++ compressed1 ++ Array.fill[Byte](5)(
          0x33.toByte
        )
      inflater.setInput(new Array[Byte](0))
      assertEquals(0, inflater.inflate(new Array[Byte](0)))
      inflater.setInput(compPadded, compPadded.length, 0)
      assertEquals(0, inflater.inflate(tinyOut, tinyOut.length, 0))

      inflater.setInput(compPadded, 19, compressed1.length)
      val decodedBos = new ByteArrayOutputStream()
      while (!inflater.finished()) {
        System.gc()
        val n = inflater.inflate(tinyOut, 0, tinyOut.length)
        if (n > 0) decodedBos.write(tinyOut, 0, n)
      }
      assertArrayEquals(expectedRound1, decodedBos.toByteArray())

      // Round 2: reset() and reuse both Deflater & Inflater with same backing
      // array for non-overlapping input and output slices.
      deflater.reset()
      inflater.reset()
      val shared = new Array[Byte](4096)
      for (i <- 0 until 512) shared(i) = ((i * 7 + 1) & 0xff).toByte
      deflater.setInput(shared, 0, 512)
      deflater.finish()
      var compLen = 0
      while (!deflater.finished()) {
        compLen += deflater.deflate(shared, 1024 + compLen, 1024 - compLen)
      }
      inflater.setInput(shared, 1024, compLen)
      var decLen = 0
      while (!inflater.finished()) {
        decLen += inflater.inflate(shared, 2048 + decLen, 1024 - decLen)
      }
      assertEquals(512, decLen)
      assertArrayEquals(
        shared.slice(0, 512),
        shared.slice(2048, 2048 + decLen)
      )

      // Round 3: preset dictionary across GC between Z_NEED_DICT and resume.
      deflater.reset()
      inflater.reset()
      val dict = "preset-dictionary-payload-0123456789".getBytes("UTF-8")
      val dictMsg =
        "preset-dictionary-payload-0123456789 repeated preset-dictionary-payload-0123456789"
          .getBytes("UTF-8")
      deflater.setDictionary(dict, 0, dict.length)
      deflater.setInput(dictMsg, 0, dictMsg.length)
      deflater.finish()
      val dictCompBuf = new Array[Byte](512)
      val dictCompLen = deflater.deflate(dictCompBuf)
      assertTrue(deflater.finished())

      inflater.setInput(dictCompBuf, 0, dictCompLen)
      val dictOut = new Array[Byte](512)
      assertEquals(0, inflater.inflate(dictOut))
      assertTrue(inflater.needsDictionary())
      System.gc()
      inflater.setDictionary(dict, 0, dict.length)
      System.gc()
      val dictDecLen = inflater.inflate(dictOut)
      assertTrue(inflater.finished())
      assertArrayEquals(dictMsg, dictOut.take(dictDecLen))

      // Idempotent repeated end().
      deflater.end()
      deflater.end()
      inflater.end()
      inflater.end()
    } finally {
      deflater.end()
      inflater.end()
    }
  }
}

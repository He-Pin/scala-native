package scala.scalanative.runtime

import java.nio.file.{Files, Paths}

import org.junit.Assert._
import org.junit.Assume._
import org.junit.Test

import scala.scalanative.junit.utils.AssumesHelper
import scala.scalanative.meta.LinktimeInfo
import scala.scalanative.unsafe._
import scala.scalanative.unsigned._

class NativeThreadStackTest {
  import NativeThreadStackTest.Native._

  // Starting a thread used to write to up to 1 MB of its stack.
  @Test def unusedStackTakesNoMemory(): Unit = {
    AssumesHelper.assumeMultithreadingIsEnabled()
    assumeTrue("needs mincore(2)", LinktimeInfo.isLinux)
    assumeFalse("a write takes 2 MB at once", hugePagesAreAlwaysUsed)

    var resident = -1
    val thread = new Thread(
      null,
      () => resident = residentPagesBelow(128 * 1024, 512 * 1024),
      "unused-stack",
      4L * 1024 * 1024
    )
    thread.start()
    thread.join()
    assertEquals(0, resident)
  }

  private def hugePagesAreAlwaysUsed: Boolean = {
    val setting = Paths.get("/sys/kernel/mm/transparent_hugepage/enabled")
    Files.exists(setting) &&
      new String(Files.readAllBytes(setting)).contains("[always]")
  }

  // Of the running thread's stack, from `near` to `far` bytes below this frame
  private def residentPagesBelow(near: Int, far: Int): Int =
    if (!LinktimeInfo.isLinux) -1
    else {
      val page = pageSize().toLong
      val here = stackalloc[Byte]()
      val from = (here.toLong - far) / page * page
      val pages = ((far - near) / page).toInt
      val states = new scala.Array[Byte](pages)
      val status = mincore(
        fromRawPtr[Byte](Intrinsics.castLongToRawPtr(from)),
        (pages * page).toCSize,
        states.at(0)
      )
      assertEquals("mincore failed", 0, status)
      states.count(state => (state & 1) != 0)
    }
}

object NativeThreadStackTest {
  @extern private[runtime] object Native {
    def mincore(addr: Ptr[Byte], length: CSize, vec: Ptr[Byte]): CInt = extern

    @name("scalanative_page_size")
    def pageSize(): CSize = extern
  }
}

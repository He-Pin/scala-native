package scala.scalanative.codegen

import java.nio.charset.StandardCharsets.UTF_8
import java.nio.file.Files

import org.junit.Assert._
import org.junit.Test

import scala.scalanative.build
import scala.scalanative.codegen.llvm.ir.BitcodeWriterTest.disassemble

/** Verifies compiler-side `!helix.non_pinned_alloc` metadata emission. */
class HelixNonPinnedAllocTest extends CodeGenSpec {

  private val allocSources = Map(
    "Main.scala" ->
      """|class SmallBox(var value: Int)
         |object Main {
         |  @noinline def mkSmall(v: Int): SmallBox = new SmallBox(v)
         |  @noinline def mkBytes(n: Int): Array[Byte] = new Array[Byte](n)
         |  @noinline def mkRefs(n: Int): Array[Object] = new Array[Object](n)
         |  @noinline def mkBlob(n: Int): scala.scalanative.runtime.BlobArray =
         |    scala.scalanative.runtime.BlobArray.alloc(n)
         |  def main(args: Array[String]): Unit = {
         |    val s = mkSmall(args.length)
         |    val b = mkBytes(args.length + 4)
         |    val r = mkRefs(args.length + 2)
         |    val bl = mkBlob(args.length + 8)
         |    println(s.value + b.length + r.length + bl.length)
         |  }
         |}""".stripMargin
  )

  private def smallAllocLines(
      textual: Boolean,
      gc: build.GC = build.GC.helix
  ): Seq[String] =
    codegen(
      entry = "Main",
      sources = allocSources,
      setupConfig = _.withGC(gc).withEmitTextualIR(textual)
    ) {
      case (_, _, outfiles) =>
        val modules =
          if (textual)
            outfiles.map(p => new String(Files.readAllBytes(p), UTF_8))
          else outfiles.filter(_.toString.endsWith(".bc")).map(disassemble)
        modules.flatMap { mod =>
          mod.linesIterator
            .filter(l =>
              l.contains("call ") && l.contains("scalanative_GC_alloc_small")
            )
            .toSeq
        }
    }

  private def assertSmallClassAnnotated(textual: Boolean): Unit = {
    val lines = smallAllocLines(textual = textual, gc = build.GC.helix)
    assertTrue(
      s"expected SmallBox alloc_small call (textual=$textual), got:\n" +
        lines.take(10).mkString("\n"),
      lines.exists(_.contains("SmallBox"))
    )
    val smallBoxCalls = lines.filter(_.contains("SmallBox"))
    smallBoxCalls.foreach { line =>
      assertTrue(
        s"missing !helix.non_pinned_alloc on SmallBox " +
          s"(textual=$textual): $line",
        line.contains("!helix.non_pinned_alloc")
      )
    }
    // Verify regular small class stays <= 8 KiB conservative floor.
    val sizePat = "i64 ([0-9]+)".r
    smallBoxCalls.foreach { line =>
      val sz = sizePat.findFirstMatchIn(line).map(_.group(1).toLong)
      assertTrue(
        s"SmallBox size must be in (0, 8192]: $line",
        sz.exists(v => v > 0L && v <= 8192L)
      )
    }
    val nonClassCalls = lines.filter(l =>
      l.contains("BlobArray") || l.contains("ByteArray") ||
        l.contains("ObjectArray")
    )
    nonClassCalls.foreach { line =>
      assertFalse(
        s"unexpected !helix.non_pinned_alloc (textual=$textual): $line",
        line.contains("!helix.non_pinned_alloc")
      )
    }
  }

  @Test def emitsMetadataInTextualIR(): Unit =
    assertSmallClassAnnotated(textual = true)

  @Test def emitsMetadataInDirectBitcode(): Unit =
    assertSmallClassAnnotated(textual = false)

  @Test def omitsMetadataForNonHelixGC(): Unit = {
    val lines = smallAllocLines(textual = true, gc = build.GC.immix)
    assertFalse(
      "non-Helix GC must not emit !helix.non_pinned_alloc",
      lines.exists(_.contains("!helix.non_pinned_alloc"))
    )
  }
}

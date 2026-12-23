package scala.scalanative.codegen

import java.nio.charset.StandardCharsets.UTF_8
import java.nio.file.Files

import org.junit.Assert._
import org.junit.{Assume, Test}

import scala.scalanative.codegen.llvm.ir.BitcodeWriterTest.{clang, disassemble}

/** The aarch64 trap-based GC poll must not block hoisting loads out of loops.
 */
class GCPollMemoryEffectsTest extends CodeGenSpec {

  private val source = Map(
    "Main.scala" ->
      """|object Main {
         |  var values: Array[Int] = Array(1, 2, 3)
         |  def sum(): Int = {
         |    var s = 0
         |    var i = 0
         |    while (i < values.length) { s += values(i); i += 1 }
         |    s
         |  }
         |  def main(args: Array[String]): Unit = println(sum())
         |}""".stripMargin
  )

  /** Attributes of the poll calls, as LLVM reads them. */
  private def pollAttributes(
      textual: Boolean,
      gc: scala.scalanative.build.GC = scala.scalanative.build.GC.immix
  ): Seq[String] =
    codegen(
      entry = "Main",
      sources = source,
      setupConfig = _.withTargetTriple("arm64-apple-macosx11.0.0")
        .withGC(gc)
        .withMultithreading(true)
        .withGarbageCollectorConfig(_.withTrapBasedYieldPoints(true))
        .withEmitTextualIR(textual)
    ) {
      case (_, _, outfiles) =>
        val modules =
          if (textual)
            outfiles.map(p => new String(Files.readAllBytes(p), UTF_8))
          else outfiles.filter(_.toString.endsWith(".bc")).map(disassemble)
        val GroupId = """#\d+""".r
        modules.flatMap { module =>
          val lines = module.linesIterator.toVector
          lines.filter(_.contains("asm sideeffect \"ldr x16")).map { poll =>
            // Textual IR writes the attributes inline, bitcode as a `#N` group
            val attrs = poll.substring(poll.lastIndexOf(')') + 1).trim
            GroupId
              .findFirstIn(attrs)
              .flatMap(id => lines.find(_.startsWith(s"attributes $id =")))
              .getOrElse(attrs)
          }
        }
    }

  @Test def pollTouchesOnlyInaccessibleMemory(): Unit = {
    Assume.assumeTrue("clang not found", clang.isDefined)
    val attrs = pollAttributes(textual = false)
    assertTrue("no poll found", attrs.nonEmpty)
    for (a <- attrs) {
      // LLVM 16+ shows it as `memory(...)`
      assertTrue(
        a,
        a.contains("memory(inaccessiblemem: readwrite)") ||
          a.contains("inaccessiblememonly")
      )
      assertTrue(a, a.contains("nounwind"))
    }
  }

  @Test def helixPollDoesNotMarkInaccessibleMemOnly(): Unit = {
    Assume.assumeTrue("clang not found", clang.isDefined)
    val attrs =
      pollAttributes(textual = false, gc = scala.scalanative.build.GC.helix)
    assertTrue("no poll found", attrs.nonEmpty)
    for (a <- attrs) {
      assertFalse(a, a.contains("memory(inaccessiblemem: readwrite)"))
      assertFalse(a, a.contains("inaccessiblememonly"))
      assertTrue(a, a.contains("nounwind"))
    }
  }

  @Test def textualIRKeepsThePollUnannotated(): Unit = {
    val attrs = pollAttributes(textual = true)
    assertTrue("no poll found", attrs.nonEmpty)
    attrs.foreach(a => assertEquals("", a))
  }

  @Test def helixCompressedPinRefRegEmitsOpaqueAsmWithoutDecl(): Unit = {
    Assume.assumeTrue("clang not found", clang.isDefined)
    val refSources = Map(
      "Main.scala" ->
        """|final class Box(var v: AnyRef)
           |object Main {
           |  @noinline def copyTwice(src: Box): Box = {
           |    val x = src.v
           |    val a = new Box(x)
           |    val b = new Box(x)
           |    if (a.v eq b.v) a else b
           |  }
           |  def main(args: Array[String]): Unit = println(copyTwice(new Box(args)))
           |}""".stripMargin
    )
    codegen(
      entry = "Main",
      sources = refSources,
      setupConfig = _.withTargetTriple("arm64-apple-macosx11.0.0")
        .withGC(scala.scalanative.build.GC.helix)
        .withMultithreading(true)
        .withEmitTextualIR(false)
    ) {
      case (_, _, outfiles) =>
        val modules =
          outfiles.filter(_.toString.endsWith(".bc")).map(disassemble)
        val GroupId = """#\d+""".r
        val pinLines = modules.flatMap { module =>
          assertFalse(
            "Compiler-only pin_ref_reg must never emit an extern declaration",
            module.contains("scalanative_GC_helix_pin_ref_reg")
          )
          val lines = module.linesIterator.toVector
          lines.filter(_.contains("asm sideeffect \"\", \"=r,0\"")).map { ln =>
            val attrs = ln.substring(ln.lastIndexOf(')') + 1).trim
            GroupId
              .findFirstIn(attrs)
              .flatMap(id => lines.find(_.startsWith(s"attributes $id =")))
              .getOrElse(attrs)
          }
        }
        assertTrue(
          "Compressed Helix refs must emit opaque pin_ref_reg inline asm",
          pinLines.nonEmpty
        )
        for (a <- pinLines) {
          assertTrue(
            a,
            a.contains("memory(inaccessiblemem: readwrite)") ||
              a.contains("inaccessiblememonly")
          )
          assertTrue(a, a.contains("nounwind"))
        }
    }
  }
}

package scala.scalanative.codegen

import java.nio.charset.StandardCharsets.UTF_8
import java.nio.file.Files

import org.junit.Assert._
import org.junit.Test

import scala.scalanative.build
import scala.scalanative.codegen.llvm.HelixLLVMCodeGen

/** Array length loads carry `!invariant.load` under Helix, and nothing else
 *  that happens to share the array header's shape does.
 */
class HelixInvariantArrayLengthTest extends CodeGenSpec {

  // `TwoInts` is laid out like an array header: a header word followed by two
  // ints. Its first field sits at the index of an array's length.
  private val sources = Map(
    "Main.scala" ->
      """|class TwoInts(var first: Int, var second: Int)
         |object Main {
         |  @noinline def lengthOf(a: Array[Int]): Int = a.length
         |  @noinline def elementOf(a: Array[Long], i: Int): Long = a(i)
         |  @noinline def refLengthOf(a: Array[String]): Int = a.length
         |  @noinline def firstOf(p: TwoInts): Int = p.first
         |  def main(args: Array[String]): Unit = {
         |    val ints = new Array[Int](args.length + 3)
         |    val longs = new Array[Long](args.length + 3)
         |    val p = new TwoInts(args.length, 7)
         |    p.first += 1
         |    val lengths = lengthOf(ints) + refLengthOf(args)
         |    println(lengths + elementOf(longs, 1) + firstOf(p))
         |  }
         |}""".stripMargin
  )

  /** The `load i32` lines of the function whose mangled name has `marker`. */
  private def intLoadsOf(gc: build.GC, marker: String): Seq[String] =
    codegen(
      entry = "Main",
      sources = sources,
      setupConfig = _.withGC(gc).withEmitTextualIR(true)
    ) {
      case (_, _, outfiles) =>
        val modules: Seq[String] =
          outfiles.map(p => new String(Files.readAllBytes(p), UTF_8))
        val functions: Seq[String] =
          modules.flatMap(m => m.split("\ndefine ").toSeq.drop(1))
        val bodies: Seq[String] = functions.filter { (body: String) =>
          val header = body.linesIterator.next()
          header.contains("Main$") && header.contains(marker)
        }
        assertTrue(s"no function matching $marker", bodies.nonEmpty)
        bodies.flatMap { body =>
          body.linesIterator.filter(l => l.contains("= load i32,")).toSeq
        }
    }

  private def assertAllInvariant(gc: build.GC, marker: String): Unit = {
    val loads = intLoadsOf(gc, marker)
    assertTrue(s"expected a length load in $marker", loads.nonEmpty)
    loads.foreach { l =>
      assertTrue(
        s"missing !invariant.load in $marker: $l",
        l.contains("!invariant.load")
      )
    }
  }

  private def assertNoneInvariant(gc: build.GC, marker: String): Unit = {
    val loads = intLoadsOf(gc, marker)
    assertTrue(s"expected an int load in $marker", loads.nonEmpty)
    loads.foreach { l =>
      assertFalse(
        s"unexpected !invariant.load in $marker: $l",
        l.contains("!invariant.load")
      )
    }
  }

  @Test def arrayLengthLoadsAreInvariantUnderHelix(): Unit = {
    assertAllInvariant(build.GC.helix, "lengthOf")
    assertAllInvariant(build.GC.helix, "refLengthOf")
    // The bounds check of an element access reads the length the same way.
    assertAllInvariant(build.GC.helix, "elementOf")
  }

  @Test def mutableFieldShapedLikeTheHeaderIsNotInvariant(): Unit =
    assertNoneInvariant(build.GC.helix, "firstOf")

  @Test def otherCollectorsAreUnaffected(): Unit =
    assertNoneInvariant(build.GC.immix, "lengthOf")

  @Test def switchDefaultsToOnAndTurnsOffExplicitly(): Unit = {
    def on(v: Option[String]) =
      HelixLLVMCodeGen.invariantArrayLengthEnabled(_ => v)
    assertTrue(on(None))
    assertTrue(on(Some("1")))
    assertTrue(on(Some("")))
    assertFalse(on(Some("0")))
    assertFalse(on(Some(" false ")))
    assertFalse(on(Some("FALSE")))
  }

  @Test def onlyArrayTypesCountAsArrays(): Unit = {
    import scala.scalanative.nir
    assertTrue(HelixLLVMCodeGen.isArrayTyped(nir.Type.Array(nir.Type.Int)))
    assertTrue(
      HelixLLVMCodeGen.isArrayTyped(
        nir.Type.Ref(nir.Global.Top("scala.scalanative.runtime.IntArray"))
      )
    )
    assertFalse(HelixLLVMCodeGen.isArrayTyped(nir.Rt.Object))
    assertFalse(HelixLLVMCodeGen.isArrayTyped(nir.Type.Ptr))
  }
}

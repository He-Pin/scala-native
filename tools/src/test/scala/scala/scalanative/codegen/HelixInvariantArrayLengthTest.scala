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

  // `TwoInts` and `MyArray` are laid out like an array header: a header word
  // followed by two ints. Their first field sits at the index of an array's
  // length; `MyArray` also checks that `*Array` user class names are never
  // misclassified as runtime arrays.
  private val sources = Map(
    "Main.scala" ->
      """|class TwoInts(var first: Int, var second: Int)
         |class MyArray(var first: Int, var second: Int)
         |object Main {
         |  @noinline def lengthOf(a: Array[Int]): Int = a.length
         |  @noinline def elementOf(a: Array[Long], i: Int): Long = a(i)
         |  @noinline def intElementOf(a: Array[Int], i: Int): Int = a(i)
         |  @noinline def intElementAtOne(a: Array[Int]): Int = a(1)
         |  @noinline def refLengthOf(a: Array[String]): Int = a.length
         |  @noinline def firstOf(p: TwoInts): Int = p.first
         |  @noinline def firstOfMyArray(p: MyArray): Int = p.first
         |  def main(args: Array[String]): Unit = {
         |    val ints = new Array[Int](args.length + 3)
         |    val longs = new Array[Long](args.length + 3)
         |    val p = new TwoInts(args.length, 7)
         |    val m = new MyArray(args.length, 9)
         |    p.first += 1
         |    m.first += 1
         |    val lengths = lengthOf(ints) + refLengthOf(args)
         |    val elems = elementOf(longs, 1) + intElementOf(ints, 1) + intElementAtOne(ints)
         |    println(lengths + elems + firstOf(p) + firstOfMyArray(m))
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

  @Test def mutableFieldShapedLikeTheHeaderIsNotInvariant(): Unit = {
    assertNoneInvariant(build.GC.helix, "firstOf")
    assertNoneInvariant(build.GC.helix, "firstOfMyArray")
  }

  @Test def mutableIntArrayElementsAreNotInvariant(): Unit = {
    for (marker <- Seq("intElementOf", "intElementAtOne")) {
      val loads = intLoadsOf(build.GC.helix, marker)
      val invLoads = loads.filter(_.contains("!invariant.load"))
      val nonInvLoads = loads.filterNot(_.contains("!invariant.load"))
      assertEquals(
        s"expected exactly 1 invariant length load in $marker, got: $loads",
        1,
        invLoads.size
      )
      assertTrue(
        s"expected mutable element load without !invariant.load in $marker, got: $loads",
        nonInvLoads.nonEmpty
      )
    }
  }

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
    assertFalse(
      HelixLLVMCodeGen.isArrayTyped(nir.Type.Ref(nir.Global.Top("MyArray")))
    )
  }
}

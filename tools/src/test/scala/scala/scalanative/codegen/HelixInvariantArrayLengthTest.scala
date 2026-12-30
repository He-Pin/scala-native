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

  @Test def helixStateHeapBaseAndSizeCarryInvariantLoad(): Unit = {
    val stateSources = Map(
      "Main.scala" ->
        """|import scala.scalanative.unsafe._
           |
           |final class Box(var ref: AnyRef)
           |
           |object Main {
           |  @noinline def writeRawAndField(slot: Ptr[AnyRef], box: Box, other: Box, v: AnyRef): AnyRef = {
           |    !slot = v
           |    box.ref = v
           |    // Another object, so that the stored value is not reused.
           |    other.ref
           |  }
           |
           |  def main(args: Array[String]): Unit = {
           |    val b = new Box(args)
           |    val s = stackalloc[AnyRef]()
           |    !s = args
           |    println(writeRawAndField(s, b, new Box(b), args))
           |  }
           |}""".stripMargin
    )
    codegen(
      entry = "Main",
      sources = stateSources,
      setupConfig = _.withGC(build.GC.helix)
        .withMode(build.Mode.releaseFast)
        .withOptimize(true)
        .withEmitTextualIR(true)
        .withGarbageCollectorConfig(_.withCompressedReferences(false))
    ) {
      case (_, _, outfiles) =>
        val irText = outfiles
          .map(p => new String(Files.readAllBytes(p), UTF_8))
          .mkString("\n")
        val fnBody = irText
          .split("\ndefine ")
          .toSeq
          .drop(1)
          .find { body =>
            val hdr = body.linesIterator.next()
            hdr.contains("Main$") && hdr.contains("writeRawAndField")
          }
          .getOrElse(sys.error("missing writeRawAndField in emitted LLVM IR"))
        val lines = fnBody.linesIterator.toSeq
        val gepIdxByReg = scala.collection.mutable.Map.empty[String, Int]
        val gepPat =
          """^\s*(%[^\s=]+)\s*=\s*getelementptr.*@"scalanative_GC_helix_state",\s*i32\s+0,\s*i32\s+(\d+)""".r
        val loadPat = """^\s*%[^\s=]+\s*=\s*load\b.*,\s*ptr\s+(%[^\s,]+)""".r
        lines.foreach { line =>
          gepPat.findFirstMatchIn(line).foreach { m =>
            gepIdxByReg(m.group(1)) = m.group(2).toInt
          }
        }
        val loadsByField = scala.collection.mutable.Map
          .empty[Int, scala.collection.mutable.ArrayBuffer[String]]
        lines.foreach { line =>
          loadPat.findFirstMatchIn(line).foreach { m =>
            gepIdxByReg.get(m.group(1)).foreach { fIdx =>
              loadsByField
                .getOrElseUpdate(
                  fIdx,
                  scala.collection.mutable.ArrayBuffer.empty
                ) += line
            }
          }
        }
        // Fields 4 (heapBase) and 5 (heapSize) MUST carry !invariant.load.
        Seq(
          HelixBarriers.GCHelixStateHeapBaseIdx.value -> "heapBase",
          HelixBarriers.GCHelixStateHeapSizeIdx.value -> "heapSize"
        ).foreach {
          case (fIdx, name) =>
            val floads = loadsByField.getOrElse(fIdx, Seq.empty)
            assertTrue(
              s"expected $name load in writeRawAndField",
              floads.nonEmpty
            )
            floads.foreach { l =>
              assertTrue(
                s"$name load must carry !invariant.load: $l",
                l.contains("!invariant.load")
              )
            }
        }
        // Fields 0 (evacActive), 1 (markingActive), and 10 (cardTableBias)
        // are STW-mutable and MUST NEVER carry !invariant.load.
        Seq(
          HelixBarriers.GCHelixStateEvacIdx.value -> "evacActive",
          HelixBarriers.GCHelixStateMarkingIdx.value -> "markingActive",
          HelixBarriers.GCHelixStateCardTableBiasIdx.value -> "cardTableBias"
        ).foreach {
          case (fIdx, name) =>
            val floads = loadsByField.getOrElse(fIdx, Seq.empty)
            assertTrue(
              s"expected $name load in writeRawAndField",
              floads.nonEmpty
            )
            floads.foreach { l =>
              assertFalse(
                s"STW-mutable $name load must NOT carry !invariant.load: $l",
                l.contains("!invariant.load")
              )
            }
        }
    }
  }
}

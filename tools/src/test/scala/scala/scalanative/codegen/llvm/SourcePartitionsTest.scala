package scala.scalanative
package codegen
package llvm

import org.junit.Assert._
import org.junit.Test

class SourcePartitionsTest {
  import CodeGen.SourcePartition

  private def method(dir: String, file: String, name: String, insts: Int) = {
    val source = nir.SourceFile.Relative(s"$dir/$file")
    implicit val pos: nir.SourcePosition = nir.SourcePosition(source, 1, 1)
    implicit val scopeId: nir.ScopeId = nir.ScopeId.TopLevel
    implicit val fresh: nir.Fresh = nir.Fresh()
    val body = nir.Inst.Label(fresh(), Nil) +:
      Seq.fill(insts - 2)(
        nir.Inst.Let(fresh(), nir.Op.Copy(nir.Val.Int(1)), nir.Next.None)
      ) :+ nir.Inst.Ret(nir.Val.Unit)
    val sig = nir.Sig.Method(name, Seq(nir.Type.Unit))
    nir.Defn.Define(
      nir.Attrs.None,
      nir.Global.Member(nir.Global.Top(s"$dir.$file"), sig),
      nir.Type.Function(Nil, nir.Type.Unit),
      body
    )
  }

  private def directoryOf(defn: nir.Defn): String =
    defn.pos.source.directory.getOrElse("")

  private def partition(defns: Seq[nir.Defn], maxInsts: Int) =
    CodeGen.sourcePartitions(defns, directoryOf(_), maxInsts)

  private val small = Seq(
    method("small", "A.scala", "a", 10),
    method("small", "B.scala", "b", 10)
  )
  private val large =
    for {
      file <- 0 until 64
      name <- Seq("a", "b")
    } yield method("large", s"F$file.scala", name, 20)

  @Test def smallDirectoriesStayWhole(): Unit =
    assertEquals(
      Seq(SourcePartition("small", None) -> small),
      partition(small, maxInsts = 100)
    )

  @Test def largeDirectoriesAreSplitBySourceFile(): Unit = {
    val parts = partition(small ++ large, maxInsts = 700)
    val (largeParts, others) = parts.partition(_._1.directory == "large")
    assertEquals(Seq(SourcePartition("small", None) -> small), others)
    assertTrue(s"${largeParts.size} parts", largeParts.size > 1)
    assertTrue(largeParts.forall(_._1.chunk.isDefined))
    assertEquals(
      "lost or repeated definitions",
      large.map(_.name).sorted(nir.Global.globalOrdering),
      largeParts
        .flatMap(_._2.map(_.name))
        .sorted(nir.Global.globalOrdering)
    )
    largeParts
      .flatMap {
        case (id, defns) =>
          defns.map(_.pos.source.filename -> id).distinct
      }
      .groupBy(_._1)
      .foreach {
        case (file, ids) =>
          assertEquals(s"$file is in many parts", 1, ids.size)
      }
    val names = parts.map(_._1.name)
    assertEquals(names.distinct, names)
  }

  @Test def partitionsDoNotDependOnOrder(): Unit = {
    def ids(defns: Seq[nir.Defn]) =
      partition(defns, maxInsts = 700).map {
        case (id, defns) => id -> defns.map(_.name).toSet
      }
    assertEquals(ids(small ++ large), ids((small ++ large).reverse))
  }

  @Test def partsHaveSimilarSizes(): Unit = {
    val sizes = partition(large, maxInsts = 700).map(_._2.size)
    assertEquals(4, sizes.size)
    assertEquals(large.size, sizes.sum)
    assertTrue(s"$sizes", sizes.max - sizes.min <= 4)
  }

  @Test def directoryOfOneLargeFileStaysWhole(): Unit = {
    val defns = method("mixed", "Large.scala", "a", 900) +:
      Seq("A", "B", "Z").map(name => method("mixed", s"$name.scala", "a", 50))
    assertEquals(
      Seq(SourcePartition("mixed", None) -> defns),
      partition(defns, maxInsts = 700)
    )
  }

  @Test def largestPartitionsGoFirst(): Unit = {
    val weights = partition(small ++ large, maxInsts = 700).map {
      case (_, defns) =>
        defns.collect { case defn: nir.Defn.Define => defn.insts.size }.sum
    }
    assertEquals(weights.sorted.reverse, weights)
  }
}

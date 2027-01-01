package scala.scalanative.codegen

import java.nio.charset.StandardCharsets.UTF_8
import java.nio.file.Files

import org.junit.Assert._
import org.junit.Test

import scala.scalanative.build.{GC, NativeConfig}

/** `!tbaa` and `!range` metadata of field and array accesses. */
class AccessMetadataTest extends CodeGenSpec {

  private val source = Map(
    "Main.scala" ->
      """|import scala.scalanative.runtime.{Intrinsics, RawPtr}
         |class Box { var n: Int = 0 }
         |object Main {
         |  @noinline def touch(box: Box, a: Array[Double], b: Array[Int], p: RawPtr): Int = {
         |    a(0) = 1.0
         |    b(0) = 2
         |    box.n = 3
         |    Intrinsics.storeInt(p, 4)
         |    a.length + b.length
         |  }
         |  def main(args: Array[String]): Unit = {
         |    val p = Intrinsics.castLongToRawPtr(args.length.toLong)
         |    println(touch(new Box, new Array[Double](1), new Array[Int](1), p))
         |  }
         |}""".stripMargin
  )

  /** The instructions of `Main.touch` and the metadata of its module. */
  private def touch(
      source: Map[String, String],
      setupConfig: NativeConfig => NativeConfig
  ): (Seq[String], Map[String, String]) = {
    // Other modules only declare it
    def isTouch(line: String): Boolean =
      line.startsWith("define") && line.contains("touch")
    codegen("Main", source, setupConfig) {
      case (_, _, outfiles) =>
        val module = outfiles
          .map(p => new String(Files.readAllBytes(p), UTF_8))
          .find(_.linesIterator.exists(isTouch))
          .getOrElse(throw new AssertionError("Main.touch not found"))
        val lines = module.linesIterator.toVector
        val body = lines
          .dropWhile(!isTouch(_))
          .takeWhile(_ != "}")
        val Node = """(![0-9]+) = (?:distinct )?(!\{.*\})""".r
        val nodes = lines.collect { case Node(id, node) => id -> node }.toMap
        (body, nodes)
    }
  }

  private def attached(inst: String, kind: String): Option[String] =
    s"""!$kind (![0-9]+)""".r.findFirstMatchIn(inst).map(_.group(1))

  /** The name of the type of a TBAA access tag. */
  private def tbaaType(tag: String, nodes: Map[String, String]): String = {
    val typeNode =
      """!\{(![0-9]+),""".r.findFirstMatchIn(nodes(tag)).get.group(1)
    """!"([^"]*)"""".r.findFirstMatchIn(nodes(typeNode)).get.group(1)
  }

  @Test def tagsFieldAndArrayAccesses(): Unit = {
    val (body, nodes) = touch(source, _.withMultithreading(true))
    def tbaaOf(p: String => Boolean): Set[String] =
      body.filter(p).flatMap(attached(_, "tbaa")).map(tbaaType(_, nodes)).toSet

    assertEquals(Set("element double"), tbaaOf(_.contains("store double")))
    assertEquals(
      Set("element i32", "field i32"),
      tbaaOf(l => l.contains("store i32") && l.contains("!tbaa"))
    )
    val lengths =
      body.filter(l => l.contains("load i32") && l.contains("!range"))
    // `a.length`, `b.length` and the bounds checks of `a(0)` and `b(0)`
    assertEquals(4, lengths.size)
    for (length <- lengths) {
      assertEquals(Set("array length i32"), tbaaOf(_ == length))
      assertEquals(
        "!{i32 0, i32 -2147483648}",
        nodes(attached(length, "range").get)
      )
    }
    // The store through a pointer may alias anything
    val raw = body.filter(l => l.contains("store") && l.contains("i32 4,"))
    assertEquals(1, raw.size)
    assertEquals(None, attached(raw.head, "tbaa"))
  }

  /** Helix keeps references in 32-bit slots, tagged as the words they are on
   *  the load and on the store side alike.
   */
  @Test def tagsCompressedReferences(): Unit = {
    val source = Map(
      "Main.scala" ->
        """|class Node { var next: Node = null }
           |object Main {
           |  @noinline def touch(node: Node, nodes: Array[Node]): Node = {
           |    node.next = nodes(0)
           |    nodes(1) = node.next
           |    node.next
           |  }
           |  def main(args: Array[String]): Unit =
           |    println(touch(new Node, new Array[Node](2)))
           |}""".stripMargin
    )
    val (body, nodes) = touch(source, _.withMultithreading(true).withGC(GC.helix))
    val tagged = body.filter(_.contains("!tbaa"))
    for (access <- Seq("load atomic i32", "store atomic i32"))
      assertEquals(
        access,
        Set("field i32", "element i32"),
        tagged
          .filter(_.contains(access))
          .flatMap(attached(_, "tbaa"))
          .map(tbaaType(_, nodes))
          .toSet
      )
    assertEquals(
      "A reference slot is only accessed as a 32-bit word",
      Nil,
      tagged.filterNot(l =>
        l.contains(" i32") ||
          tbaaType(attached(l, "tbaa").get, nodes) == "helix flags i8"
      )
    )
  }

  /** Only the collector writes its flags, while every thread is stopped: a
   *  store to a field or an array leaves them as they are.
   */
  @Test def tagsTheFlagsOfTheCollector(): Unit = {
    val source = Map(
      "Main.scala" ->
        """|class Node { var next: Node = null; var on: Boolean = false }
           |object Main {
           |  @noinline def touch(node: Node, flags: Array[Boolean]): Node = {
           |    node.on = flags(0)
           |    node.next = node.next.next
           |    node.next
           |  }
           |  def main(args: Array[String]): Unit =
           |    println(touch(new Node, new Array[Boolean](2)))
           |}""".stripMargin
    )
    val (body, nodes) =
      touch(source, _.withMultithreading(true).withGC(GC.helix))
    val (flags, others) = body
      .filter(_.contains("!tbaa"))
      .partition(l => tbaaType(attached(l, "tbaa").get, nodes) == "helix flags i8")
    assertTrue("no flag is read", flags.nonEmpty)
    flags.foreach(l => assertTrue(l, l.contains("= load ") && !l.contains("store")))
    // The fields and elements that are bytes have types of their own
    val bytes = others
      .filter(l => l.contains(" i8, ") || l.contains("store i8"))
      .flatMap(attached(_, "tbaa"))
      .map(tbaaType(_, nodes))
      .toSet
    assertEquals(Set("field i8", "element i8"), bytes)
  }
}

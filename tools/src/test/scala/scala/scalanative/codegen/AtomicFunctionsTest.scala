package scala.scalanative.codegen

import java.nio.charset.StandardCharsets.UTF_8
import java.nio.file.Files

import org.junit.Assert._
import org.junit.{Assume, Test}

import scala.scalanative.codegen.llvm.ir.BitcodeWriterTest.{clang, disassemble}

/** Functions of `stdatomic.c` are written as LLVM instructions, see
 *  `codegen.llvm.AtomicFunctions`.
 */
class AtomicFunctionsTest extends CodeGenSpec {

  private val source = Map(
    "Main.scala" ->
      """|import scala.scalanative.unsafe._
         |@extern object atomics {
         |  @name("scalanative_atomic_memory_order_relaxed")
         |  def relaxed: CInt = extern
         |  @name("scalanative_atomic_memory_order_acquire")
         |  def acquire: CInt = extern
         |  @name("scalanative_atomic_memory_order_release")
         |  def release: CInt = extern
         |  @name("scalanative_atomic_memory_order_acq_rel")
         |  def acqRel: CInt = extern
         |  @name("scalanative_atomic_load_int")
         |  def load(p: Ptr[CInt]): CInt = extern
         |  @name("scalanative_atomic_load_explicit_llong")
         |  def loadLong(p: Ptr[CLongLong], order: CInt): CLongLong = extern
         |  @name("scalanative_atomic_store_explicit_int")
         |  def store(p: Ptr[CInt], v: CInt, order: CInt): Unit = extern
         |  @name("scalanative_atomic_fetch_add_byte")
         |  def addByte(p: Ptr[Byte], v: Byte): Byte = extern
         |  @name("scalanative_atomic_exchange_explicit_int")
         |  def exchange(p: Ptr[CInt], v: CInt, order: CInt): CInt = extern
         |  @name("scalanative_atomic_compare_exchange_strong_int")
         |  def cas(p: Ptr[CInt], e: Ptr[CInt], d: CInt): CBool = extern
         |  @name("scalanative_atomic_compare_exchange_weak_explicit_int")
         |  def weakCas(p: Ptr[CInt], e: Ptr[CInt], d: CInt, s: CInt, f: CInt): CBool = extern
         |  @name("scalanative_atomic_thread_fence")
         |  def fence(order: CInt): Unit = extern
         |}
         |object Main {
         |  import atomics._
         |  @noinline def run(i: Ptr[CInt], e: Ptr[CInt], l: Ptr[CLongLong], b: Ptr[Byte], order: CInt): Long = {
         |    store(i, 1, release)
         |    fence(acquire)
         |    fence(relaxed)
         |    var n = load(i) + addByte(b, 1) + exchange(i, 2, acqRel) + loadLong(l, acquire)
         |    if (cas(i, e, 3)) n += 1
         |    if (weakCas(i, e, 4, release, acqRel)) n += 1
         |    store(i, 5, order)
         |    store(i, 6, acquire)
         |    n
         |  }
         |  @noinline def mayThrow(n: Int): Int = if (n > 9) throw new RuntimeException() else n
         |  @noinline def tried(i: Ptr[CInt], n: Int): Int =
         |    try {
         |      val v = if (n > 1) mayThrow(n) else load(i)
         |      store(i, v, release)
         |      fence(acquire)
         |      if (v > 2) v else load(i) + 1
         |    } catch {
         |      case _: RuntimeException => load(i) + 2
         |    } finally store(i, 0, release)
         |  def main(args: Array[String]): Unit = {
         |    println(tried(stackalloc[CInt](), args.length))
         |    val i = stackalloc[CInt]()
         |    val e = stackalloc[CInt]()
         |    val l = stackalloc[CLongLong]()
         |    val b = stackalloc[Byte]()
         |    println(run(i, e, l, b, args.length))
         |  }
         |}""".stripMargin
  )

  private def body(
      textual: Boolean,
      triple: String,
      method: String = "run"
  ): Seq[String] =
    codegen(
      entry = "Main",
      sources = source,
      setupConfig = _.withTargetTriple(triple)
        .withMultithreading(true)
        .withEmitTextualIR(textual)
    ) {
      case (_, _, outfiles) =>
        val modules =
          if (textual)
            outfiles.map(p => new String(Files.readAllBytes(p), UTF_8))
          else outfiles.filter(_.toString.endsWith(".bc")).map(disassemble)
        val found = modules.map { module =>
          module.linesIterator
            .dropWhile { line =>
              !(line.startsWith("define") &&
                line.contains(s"Main$$D${method.length}$method"))
            }
            .takeWhile(_ != "}")
            .toVector
        }.find(_.nonEmpty)
        assertTrue(s"Main.$method not found", found.isDefined)
        found.get.map(_.trim)
    }

  private def count(lines: Seq[String], parts: String*): Int =
    lines.count(line => parts.forall(line.contains(_)))

  private def assertInPlace(lines: Seq[String]): Unit = {
    def expectOne(parts: String*): Unit =
      assertEquals(
        parts.mkString(" .. ") + "\n" + lines.mkString("\n"),
        1,
        count(lines, parts: _*)
      )
    expectOne("store atomic i32", "release, align 4")
    expectOne("fence acquire")
    assertEquals(lines.mkString("\n"), 1, count(lines, "fence "))
    expectOne("load atomic i32", "seq_cst, align 4")
    expectOne("load atomic i64", "acquire, align 8")
    expectOne("atomicrmw add", "i8", "seq_cst")
    expectOne("atomicrmw xchg", "i32", "acq_rel")
    expectOne("cmpxchg ptr", "seq_cst seq_cst")
    // The failure order of acq_rel is acquire
    expectOne("cmpxchg weak ptr", "release acquire")
    assertEquals(
      "No call for a constant memory order",
      0,
      count(lines, "call", "memory_order_")
    )
    // One order is not known, and the other is none of a store
    assertEquals(
      lines.mkString("\n"),
      2,
      count(lines, "call", "scalanative_atomic_")
    )
    assertEquals(
      2,
      count(lines, "call", "scalanative_atomic_store_explicit_int")
    )
  }

  @Test def functionsAreInstructionsInTextualIR(): Unit =
    assertInPlace(body(textual = true, "x86_64-unknown-linux-gnu"))

  @Test def functionsAreInstructionsInBitcode(): Unit = {
    Assume.assumeTrue("clang not found", clang.isDefined)
    assertInPlace(body(textual = false, "aarch64-unknown-linux-gnu"))
  }

  /** A call there has two successors, an instruction has one. */
  @Test def functionsInATryBlockAreInstructions(): Unit = {
    val lines = body(textual = true, "x86_64-unknown-linux-gnu", "tried")
    assertEquals(lines.mkString("\n"), 0, count(lines, "scalanative_atomic_"))
    assertTrue(count(lines, "load atomic i32") >= 3)
    assertEquals(1, count(lines, "fence acquire"))
    val labels = lines.collect {
      case line if line.startsWith("_") && line.contains(":") =>
        line.split(':').head
    }.toSet
    val label = "label %([\\w.]+)".r
    val used = lines.flatMap(label.findAllMatchIn(_).map(_.group(1)))
    assertTrue(lines.mkString("\n"), used.nonEmpty)
    assertEquals(Seq.empty, used.filterNot(labels))
  }

  /** `i64` may need a library function there. */
  @Test def valuesWiderThanAPointerStayCalls(): Unit = {
    val lines = body(textual = true, "armv7-unknown-linux-gnueabihf")
    assertEquals(
      lines.mkString("\n"),
      1,
      count(lines, "call", "scalanative_atomic_load_explicit_llong")
    )
    assertEquals(0, count(lines, "load atomic i64"))
    assertEquals(1, count(lines, "load atomic i32", "seq_cst"))
  }
}

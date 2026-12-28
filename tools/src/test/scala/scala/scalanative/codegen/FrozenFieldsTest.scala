package scala.scalanative
package codegen

import scala.collection.mutable

import org.junit.Assert._
import org.junit.Test

import scalanative.build.{GC, Mode}
import scalanative.linker.ReachabilityAnalysis

class FrozenFieldsTest extends OptimizerSpec {

  private val source = Map(
    "Main.scala" ->
      """|class Pair(val a: Int, val next: Pair) {
         |  var count: Int = a
         |  private var setOnce: Int = 0
         |  init(a)
         |  @noinline private def init(n: Int): Unit = setOnce = n
         |  @noinline def once: Int = setOnce
         |}
         |class Early(n: Int) {
         |  @noinline def look(): Int = Main.effect(late) + late
         |  val seen: Int = look()
         |  val late: Int = Main.effect(n)
         |}
         |class Worker(val id: Int) extends Runnable {
         |  val thread = new Thread(this)
         |  thread.start()
         |  val name: String = "worker" + Main.effect(id)
         |  def run(): Unit = println(id)
         |}
         |class Base(val top: Int) { Main.keep(this) }
         |class Derived(n: Int) extends Base(n) { val low: Int = Main.effect(n) }
         |class Cond(n: Int) { var cnt = n; if (n == 3) Main.keep(this); val last: Int = Main.effect(n) }
         |class Caught(n: Int) { try { Main.effect(n); Main.keep(this) } catch { case _: RuntimeException => () }; val last: Int = Main.effect(n) }
         |class Itself(n: Int) { private var cnt = 0; Main.keep(self()); val last: Int = Main.effect(n); @noinline private def self(): Itself = { cnt = n; this } }
         |object Main {
         |  @volatile var kept: AnyRef = null
         |  @noinline def keep(x: AnyRef): Unit = kept = x
         |  @noinline def finallyUse(p: Pair): Int = try effect(p.a) finally effect(p.a + 1)
         |  @noinline def catchUse(p: Pair): Int = try effect(p.a) catch { case _: RuntimeException => effect(p.a) }
         |  @noinline def afterTry(p: Pair): Int = { val x = try p.a catch { case _: NullPointerException => 0 }; effect(x) + p.a }
         |  @noinline def loopAfterTry(p: Pair, n: Int): Int = { var s = try p.a catch { case _: NullPointerException => 0 }; var i = 0; while (i < n) { s += effect(i); s += effect(p.next.a); i += 1 }; s }
         |  @volatile var sum = 0
         |  @noinline def effect(n: Int): Int = { sum += n; if (n == 77) throw new RuntimeException; n + 1 }
         |  @noinline def twice(p: Pair): Int = effect(p.a) + effect(p.a)
         |  @noinline def twiceMutable(p: Pair): Int = effect(p.count) + effect(p.count)
         |  @noinline def branches(p: Pair, c: Boolean): Int = if (c) effect(p.a) else effect(p.a) * 2
         |  @noinline def chain(p: Pair): Int = effect(p.next.next.a) + effect(p.next.next.a)
         |  @noinline def loop(p: Pair, n: Int): Int = { effect(p.a); var i = 0; var s = 0; while (i < n) { s += effect(p.next.a); i += 1 }; s }
         |  @noinline def loopStart(p: Pair): Int = { var i = 0; var s = 0; while (i < p.a) { s += effect(i); i += 1 }; s }
         |  @noinline def loopLate(p: Pair, n: Int): Int = { var i = 0; var s = 0; while (i < n) { s += effect(i); s += effect(p.a); i += 1 }; s }
         |  @noinline def loopRare(p: Pair, n: Int): Int = { effect(p.a); var i = 0; var s = 0; while (i < n) { if (i == 55) s += effect(p.next.a); s += effect(i); i += 1 }; s }
         |  @noinline def nested(p: Pair, n: Int): Int = { effect(p.a); var i = 0; var s = 0; while (i < n) { var j = 0; while (j < i) { s += effect(p.next.a); j += 1 }; s += effect(i); i += 1 }; s }
         |  @noinline def handler(p: Pair, n: Int): Int = try { effect(n) + effect(p.a) } catch { case _: RuntimeException => p.a }
         |  @noinline def allocates(n: Int): Int = { val p = new Pair(n, null); effect(p.a) + effect(p.a) }
         |  @noinline def length(s: String): Int = effect(s.length) + effect(s.length)
         |  @noinline def hash(s: String): Int = effect(s.hashCode) + effect(s.hashCode)
         |  def main(args: Array[String]): Unit = {
         |    val n = args.length
         |    val p = new Pair(n, new Pair(n + 1, new Pair(n + 2, null)))
         |    p.count += 1
         |    println(twice(p) + twiceMutable(p) + branches(p, n == 0) + chain(p) + loop(p, n) + loopStart(p))
         |    println(loopLate(p, n) + loopRare(p, n) + nested(p, n) + handler(p, n) + allocates(n))
         |    println(length(args(0)) + hash(args(0)) + p.once + new Early(n).look())
         |    println(finallyUse(p) + catchUse(p) + afterTry(p) + loopAfterTry(p, n))
         |    val w = new Worker(n)
         |    val d = new Derived(n)
         |    println(w.name + w.id + d.top + d.low)
         |    println(new Cond(n).last + new Caught(n).last + new Itself(n).last)
         |  }
         |}""".stripMargin
  )

  private def withProgram(f: ReachabilityAnalysis.Result => Unit): Unit =
    optimize(
      "Main",
      source,
      _.withGC(GC.helix).withMultithreading(true).withMode(Mode.releaseFast)
    ) { case (_, result) => f(result) }

  private def methods(defns: Seq[nir.Defn], owner: String) = defns.collect {
    case defn @ nir.Defn.Define(_, nir.Global.Member(o, sig), _, _, _)
        if o.id == owner =>
      sig.unmangled match {
        case nir.Sig.Method(id, _, _) => id -> defn
        case _                        => "" -> defn
      }
  }.toMap

  /** The fields that are read, in order, and if this is within a loop */
  private def loads(defn: nir.Defn.Define): Seq[(String, Boolean)] = {
    val graph = nir.ControlFlow.Graph(defn.insts)
    def inLoop(block: nir.ControlFlow.Block): Boolean = {
      val seen = mutable.Set.empty[nir.ControlFlow.Block]
      val todo = mutable.Queue(block.succ.toSeq: _*)
      while (todo.nonEmpty) {
        val next = todo.dequeue()
        if (seen.add(next)) todo ++= next.succ
      }
      seen(block)
    }
    graph.all.flatMap { block =>
      block.insts.collect {
        case nir.Inst.Let(_, nir.Op.Fieldload(_, _, name), _) =>
          val nir.Sig.Field(id, _) = name.sig.unmangled: @unchecked
          id -> inLoop(block)
      }
    }
  }

  @Test def reads(): Unit = withProgram { result =>
    val fields = FrozenFields(_ => false)(result)
    val before = methods(result.defns, "Main$")
    def check(method: String, was: Int, expected: (String, Boolean)*): Unit = {
      val defn = before(method)
      val of = Set("a", "next", "count", "count$1")
      def read(defn: nir.Defn.Define) = loads(defn).filter(l => of(l._1))
      assertEquals(method, was, read(defn).size)
      assertEquals(
        method,
        expected.sorted.toList,
        read(fields.reuse(defn)).sorted.toList
      )
    }
    check("twice", 2, "a" -> false)
    check("twiceMutable", 2, "count" -> false, "count" -> false)
    check("branches", 2, "a" -> false, "a" -> false)
    check("chain", 6, "next" -> false, "next" -> false, "a" -> false)
    // `p.next` may be null, but nothing keeps it from being read before
    check("loop", 3, "a" -> false, "next" -> false, "a" -> true)
    check("loopStart", 1, "a" -> false)
    // An exception must not come before the effects of the first iteration
    check("loopLate", 1, "a" -> true)
    // Not done by each iteration
    check("loopRare", 3, "a" -> false, "next" -> true, "a" -> true)
    check("nested", 3, "a" -> false, "next" -> false, "a" -> true)
    check("handler", 2, "a" -> false, "a" -> false)
    // A load that throws yields nothing, and shows nothing about the object
    check("finallyUse", 3, "a" -> false, "a" -> false)
    check("catchUse", 2, "a" -> false, "a" -> false)
    check("afterTry", 2, "a" -> false, "a" -> false)
    check("loopAfterTry", 3, "a" -> false, "next" -> true, "a" -> true)
  }

  @Test def fields(): Unit = withProgram { result =>
    val fields = FrozenFields(_ => false)(result)
    def of(owner: String): Map[String, Boolean] =
      result.infos.values.collect {
        case field: linker.Field if field.owner.name.top.id == owner =>
          val nir.Sig.Field(id, _) = field.name.sig.unmangled: @unchecked
          id -> fields.contains(field.name)
      }.toMap
    val string = of("java.lang.String")
    for (id <- Seq("value", "offset", "count", "coder"))
      assertTrue(id, string(id))
    assertFalse(string("cachedHashCode"))
    val pair = of("Pair")
    assertTrue(pair("a"))
    assertTrue(pair("next"))
    // Not `final`, whatever is stored to them
    assertFalse(pair("count"))
    assertFalse(pair("setOnce"))
    val early = of("Early")
    assertTrue(early("seen"))
    assertTrue(early("late"))
    // Another thread may wait for what the constructor stores after it has
    // given the object away
    val worker = of("Worker")
    assertTrue(worker("id"))
    assertFalse(worker("name"))
    assertTrue(of("Base")("top"))
    assertFalse(of("Derived")("low"))
    assertFalse(of("Cond")("last"))
    assertFalse(of("Caught")("last"))
    assertFalse(of("Itself")("last"))
    val length = methods(result.defns, "Main$")("length")
    assertEquals(1, loads(fields.reuse(length)).count(_._1 == "count"))
  }

  /** Each value is defined on every path to its use */
  private def assertDefined(defn: nir.Defn.Define): Unit = {
    val graph = nir.ControlFlow.Graph(defn.insts)
    val seen = mutable.Map.empty[nir.ControlFlow.Block, Set[nir.Local]]
    def visit(
        block: nir.ControlFlow.Block,
        check: Boolean,
        edge: (nir.ControlFlow.Block, Set[nir.Local]) => Unit
    ): Unit = {
      var known = seen(block) ++ block.params.map(_.id)
      val uses = new nir.Traverse {
        override def onVal(value: nir.Val): Unit = value match {
          case nir.Val.Local(id, _) =>
            if (!known(id)) fail(s"${defn.name.show}: ${id.show} not defined")
          case _ => super.onVal(value)
        }
        // The exception is defined by the edge itself
        override def onNext(next: nir.Next): Unit = next match {
          case nir.Next.Unwind(exc, next) =>
            val outer = known
            known += exc.id
            onNext(next)
            known = outer
          case _ => super.onNext(next)
        }
      }
      def leave(next: nir.Next): Unit = if (next ne nir.Next.None) {
        val exc = next match {
          case nir.Next.Unwind(exc, _) => Set(exc.id)
          case _                       => Set.empty[nir.Local]
        }
        edge(graph.block(next.id), known ++ exc)
      }
      block.insts.foreach { inst =>
        if (check) uses.onInst(inst)
        inst match {
          case nir.Inst.Let(n, _, unwind) =>
            leave(unwind)
            known += n
          case _ => ()
        }
      }
      val last = block.insts.last
      block.outEdges.foreach { e =>
        if (!block.insts.exists {
              case nir.Inst.Let(_, _, unwind) => unwind eq e.next
              case _                          => false
            }) leave(e.next)
      }
      assert(last ne null)
    }
    seen(graph.entry) = Set.empty
    val todo = mutable.Queue(graph.entry)
    while (todo.nonEmpty) {
      visit(
        todo.dequeue(),
        check = false,
        (to, known) => {
          val merged = seen.get(to).fold(known)(_.intersect(known))
          if (!seen.get(to).contains(merged)) {
            seen(to) = merged
            todo += to
          }
        }
      )
    }
    graph.all.foreach(visit(_, check = true, (_, _) => ()))
  }

  @Test def wholeProgramStaysValid(): Unit = withProgram { result =>
    val fields = FrozenFields(_ => false)(result)
    var changed = 0
    result.defns.foreach {
      case defn: nir.Defn.Define =>
        val after = fields.reuse(defn)
        if (after ne defn) {
          changed += 1
          assertDefined(after)
          assertEquals(
            defn.name.show,
            loads(defn).map(_._1).toSet,
            loads(after).map(_._1).toSet
          )
        }
      case _ => ()
    }
    assertTrue(s"$changed methods", changed > 100)
  }

  @Test def gate(): Unit = {
    def reuse(env: (String, String)*)(helix: Boolean) =
      HelixStatepointGate.reuseFrozenFields(helix, env.toMap.get)
    val postOpt = "GC_HELIX_POST_OPT_SP" -> "1"
    assertTrue(reuse(postOpt)(helix = true))
    assertFalse(reuse(postOpt)(helix = false))
    assertFalse(reuse()(helix = true))
    assertFalse(
      reuse(postOpt, "GC_HELIX_REUSE_FROZEN_FIELDS" -> "0")(helix = true)
    )
  }
}

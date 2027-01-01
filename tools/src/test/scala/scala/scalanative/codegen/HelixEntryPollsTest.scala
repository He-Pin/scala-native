package scala.scalanative.codegen

import scala.collection.mutable
import scala.util.Random

import org.junit.Assert._
import org.junit.Test

import scala.scalanative.build.GC
import scala.scalanative.nir

class HelixEntryPollsTest extends CodeGenSpec {
  import HelixEntryPolls.{Body, select}

  private def polling(
      calls: Array[Array[Int]],
      weight: Int => Int = _ => 1,
      isDispatch: Int => Boolean = _ => false,
      canPoll: Int => Boolean = _ => true,
      pinned: Int => Boolean = _ => false,
      repeats: Int => Boolean = _ => false,
      budget: Int = 100,
      returnBudget: Int = 100
  ): Set[Int] =
    select(
      Array.tabulate(calls.length) { i =>
        if (isDispatch(i)) Body.dispatch(calls(i))
        else Body(Array(weight(i)), Array(calls(i)), Array(Array.empty[Int]))
      },
      i => !isDispatch(i) && canPoll(i),
      pinned,
      repeats,
      budget,
      returnBudget
    ).toSet

  @Test def callsWithoutCycleNeedNoPoll(): Unit =
    assertEquals(
      Set.empty,
      polling(Array(Array(1, 2), Array(2), Array.empty[Int]))
    )

  @Test def recursionKeepsPoll(): Unit = {
    assertEquals(Set(0), polling(Array(Array(0))))
    assertEquals(1, polling(Array(Array(1), Array(2), Array(0))).size)
  }

  @Test def cycleThroughDispatchKeepsPoll(): Unit = {
    // Entered at the dispatch node, which has no code to poll in
    val calls = Array(Array(1), Array(0, 2), Array.empty[Int])
    assertEquals(
      Set(1),
      polling(calls, isDispatch = _ == 0, canPoll = _ != 0)
    )
  }

  @Test def cycleEndingAtNodesThatCannotPollKeepsPoll(): Unit = {
    // 0 and 2 are generated methods: the cycle closes between them
    val calls = Array(Array(1), Array(2), Array(0))
    assertEquals(Set(1), polling(calls, canPoll = _ == 1))
  }

  @Test def calleesOfPinnedNodeThatCannotPollKeepPoll(): Unit = {
    // 0 is a generated method that is called through its address
    val calls = Array(Array(1), Array(2, 3), Array(4), Array(4), Array[Int]())
    assertEquals(Set(0), polling(calls, pinned = _ == 0))
    assertEquals(Set(1), polling(calls, canPoll = _ != 0, pinned = _ == 0))
    assertEquals(Set(2, 3), polling(calls, canPoll = _ > 1, pinned = _ == 0))
    // The same through a call of a method in a table
    assertEquals(
      Set(2, 3),
      polling(calls, isDispatch = _ == 1, canPoll = _ != 0, pinned = _ == 0)
    )
  }

  @Test def calleesInLoopWithoutPollKeepPoll(): Unit = {
    val calls = Array(Array(1), Array(2), Array.empty[Int])
    assertEquals(Set(1), polling(calls, repeats = _ == 0))
    assertEquals(Set(2), polling(calls, canPoll = _ != 1, repeats = _ == 0))
  }

  @Test def returnsFromRecursionPoll(): Unit = {
    // Work after the recursive call, which no poll of 0 interrupts
    val calls = Array(Array(0, 1), Array.empty[Int])
    def weight(node: Int) = if (node == 0) 1 else 30
    assertEquals(Set(0), polling(calls, weight))
    assertEquals(Set(0, 1), polling(calls, weight, returnBudget = 20))
    // Before it
    calls(0) = Array(1, 0)
    assertEquals(Set(0), polling(calls, weight, returnBudget = 20))
    // In a later block, and on the way from another method of the cycle
    val block = Array(1)
    val bodies = Array(
      Body(
        Array(1, 1),
        Array(Array(1), Array(2)),
        Array(block, Array.empty[Int])
      ),
      Body(Array(5), Array(Array(0)), Array(Array.empty[Int])),
      Body(Array(30), Array(Array.empty[Int]), Array(Array.empty[Int]))
    )
    assertEquals(
      Set(1, 2),
      select(bodies, _ => true, _ => false, _ => false, 100, 20).toSet
    )
  }

  @Test def loopWork(): Unit = {
    def work(size: Int, calls: Array[Int] = Array.empty) = {
      val body = Body(
        Array(1, size, 1),
        Array(Array.empty[Int], calls, Array.empty[Int]),
        Array(Array(1), Array(1, 2), Array.empty[Int])
      )
      body.work(_ => 0) - size - 2
    }
    assertEquals(8192, work(10))
    // The plugin polls every 16 iterations at least, or in all with a call
    assertEquals(16 * 1000, work(1000))
    assertEquals(8192, work(1000, Array(0)))
    assertEquals(HelixEntryPolls.Budget, work(100000))
  }

  @Test def longCallTreesPoll(): Unit = {
    // Each level calls the next one twice: 2^20 calls below the first
    val calls = Array.tabulate(21)(i =>
      if (i == 20) Array.empty[Int] else Array(i + 1, i + 1)
    )
    assertTrue(polling(calls).nonEmpty)
    assertEquals(Set.empty, polling(calls.take(5) :+ Array.empty[Int]))
  }

  @Test def cycleOfNodesThatCannotPoll(): Unit = {
    // 0 and 1 call each other, and 2 before that
    val calls = Array(Array(2, 1), Array(0), Array.empty[Int])
    assertEquals(Set(2), polling(calls, canPoll = _ == 2))
    assertEquals(Set(2), polling(calls, _ => 1, _ == 1, _ == 2))
    // Only the end of the recursion calls 2, which may take longer than any
    // single call of the others
    val end = Array(Array(1), Array(0, 2), Array.empty[Int])
    assertEquals(Set(2), polling(end, _ => 1, _ == 1, _ == 2))
    // 0 calls 1, which calls itself or 2 through a table and is small
    val table = Array(Array(1), Array(3), Array.empty[Int], Array(1, 2))
    def weight(node: Int) = if (node == 2) 90 else 1
    assertEquals(Set(2), polling(table, weight, _ == 3, i => i == 0 || i == 2))
  }

  @Test def workBelowNodesThatCannotPoll(): Unit = {
    // 1 is small and calls 2 and 3
    val calls = Array(Array(0, 1), Array(2, 3), Array[Int](), Array[Int]())
    def weight(node: Int) = if (node < 2) 1 else 30
    assertEquals(
      Set(0, 2, 3),
      polling(calls, weight, canPoll = _ != 1, returnBudget = 20)
    )
    // The one with the most work cannot poll, nor can what it calls
    val leaves = Array(Array(1, 2, 3)) ++ Array.fill(3)(Array.empty[Int])
    assertEquals(
      Set(2, 3),
      polling(leaves, _ * -10 + 50, canPoll = _ != 1, budget = 95)
    )
    // Calls double at each level, and only the last can poll
    val tree = Array.tabulate(25)(i =>
      if (i == 24) Array.empty[Int] else Array(i + 1, i + 1)
    )
    assertEquals(
      Set(24),
      polling(tree, canPoll = i => i == 0 || i == 24, budget = 1 << 24)
    )
  }

  @Test def gate(): Unit = {
    def prune(env: (String, String)*)(helix: Boolean) =
      HelixStatepointGate.pruneEntryPolls(helix, env.toMap.get)
    val postOpt = "GC_HELIX_POST_OPT_SP" -> "1"
    assertTrue(prune(postOpt)(helix = true))
    assertFalse(prune(postOpt)(helix = false))
    assertFalse(prune()(helix = true))
    for (off <- Seq("0", "false", " False "))
      assertFalse(
        off,
        prune(postOpt, "GC_HELIX_PRUNE_ENTRY_POLLS" -> off)(helix = true)
      )
    assertTrue(
      prune(postOpt, "GC_HELIX_PRUNE_ENTRY_POLLS" -> "1")(helix = true)
    )
  }

  @Test def lowerOmitsRedundantPolls(): Unit = {
    val source = Map(
      "Main.scala" ->
        """|object Main {
           |  @noinline def chain(a: Int): Int = box(a).length + box(a + 1).length
           |  @noinline def chain2(a: Int): Int = chain(a) + chain(a + 1)
           |  @noinline def chain3(a: Int): Int = chain2(a) + chain2(a + 1)
           |  @noinline def chain4(a: Int): Int = chain3(a) + chain3(a + 1)
           |  @noinline def chain5(a: Int): Int = chain4(a) + chain4(a + 1)
           |  @noinline def box(a: Int): Array[Int] = Array(a, a + 1)
           |  @noinline def self(n: Int): Int = if (n < 2) n else self(n - 1) + self(n - 2)
           |  @noinline def loop(n: Int): Int = { var i = 0; var s = 0; while (i < n) { s += box(i).length; i += 1 }; s }
           |  def main(args: Array[String]): Unit =
           |    println(chain5(args.length) + self(args.length) + loop(args.length))
           |}""".stripMargin
    )
    link("Main", source, _.withGC(GC.helix).withMultithreading(true)) {
      case (config, result) =>
        implicit val platform: PlatformInfo = PlatformInfo(config)
        val chains = Set("chain", "chain2", "chain3", "chain4", "chain5")
        def polls(prune: Boolean): Map[String, Int] = {
          implicit val meta: Metadata =
            new Metadata(result, config, Seq.empty) {
              override lazy val withoutEntryPoll: Set[nir.Global] =
                if (!prune) Set.empty
                else
                  HelixEntryPolls.redundant(
                    Lower.shouldGenerateGCYieldPoints(_)(this)
                  )(this)
            }
          val names = chains ++ Set("self", "loop")
          val methods = result.defns
            .collect {
              case defn @ nir.Defn.Define(_, nir.Global.Member(o, sig), _, _, _)
                  if o.id == "Main$" =>
                (sig.unmangled, defn)
            }
            .collect {
              case (nir.Sig.Method(id, _, _), defn) if names(id) => id -> defn
            }
            .toMap
          methods.map {
            case (id, defn) =>
              val insts = Lower(Seq(defn))(meta, config.logger).collect {
                case d: nir.Defn.Define if d.name == defn.name => d.insts
              }.flatten
              id -> insts.count {
                case nir.Inst.Let(_, op: nir.Op.Call, _) =>
                  op.ptr == Lower.GCYield
                case _ => false
              }
          }
        }
        // The lowering itself omits polls only near the leaves of a chain
        val unpruned = polls(prune = false)
        assertEquals(1, unpruned("self"))
        assertTrue(s"$unpruned", unpruned("loop") >= 1)
        assertTrue(s"$unpruned", chains.exists(unpruned(_) == 1))
        assertEquals(
          chains.map(_ -> 0).toMap ++ Map("self" -> 1, "loop" -> 1),
          polls(prune = true)
        )
    }
  }

  @Test def randomGraphs(): Unit = {
    val rnd = new Random(42)
    var overBudget, returns = 0
    for (round <- 0 until 4000) {
      val n = 1 + rnd.nextInt(24)
      val dispatch =
        if (round % 2 == 0) Array.fill(n)(false)
        else Array.fill(n)(rnd.nextInt(5) == 0)
      val fixedMethods = (0 until n).filterNot(dispatch(_))
      // Calls of each block; a dispatch node leads to methods only
      val calls = Array.tabulate(n) { i =>
        val to = if (dispatch(i)) fixedMethods else (0 until n)
        def some(max: Int) =
          if (to.isEmpty) Array.empty[Int]
          else Array.fill(rnd.nextInt(max))(to(rnd.nextInt(to.size)))
        if (dispatch(i)) Array(some(4))
        else Array.fill(1 + rnd.nextInt(4))(some(3))
      }
      // To later blocks, and at times to any other
      val next = calls.map { blocks =>
        blocks.indices.map { b =>
          Array.fill(rnd.nextInt(3))(rnd.nextInt(blocks.length)).filter { to =>
            to > b || rnd.nextInt(4) == 0
          }
        }.toArray
      }
      val able = Array.tabulate(n)(i => !dispatch(i) && rnd.nextInt(4) != 0)
      val pins = Array.tabulate(n)(i => !dispatch(i) && rnd.nextInt(8) == 0)
      val loops = Array.tabulate(n)(i => !dispatch(i) && rnd.nextInt(12) == 0)
      val bodies = Array.tabulate(n) { i =>
        if (dispatch(i)) Body.dispatch(calls(i)(0))
        else Body(calls(i).map(_ => 1 + rnd.nextInt(20)), calls(i), next(i))
      }
      val budget = if (rnd.nextBoolean()) 60 else 30000
      val kept =
        select(bodies, able(_), pins(_), loops(_), budget, budget / 2)

      def at(node: Int) = s"round $round: $node"
      assertTrue(at(-1), kept.forall(able(_)))
      // What the pinned nodes and loops lead to polls as soon as it can
      val polled = mutable.Set.empty[Int]
      def poll(i: Int): Unit =
        if (able(i)) assertTrue(at(i), kept(i))
        else if (polled.add(i)) bodies(i).callees.foreach(poll)
      pins.indices.foreach(i => if (pins(i)) poll(i))
      loops.indices.foreach(i => if (loops(i)) bodies(i).callees.foreach(poll))

      // Those reached from a node without passing a poll
      def reach(from: Int, all: Boolean = false) = {
        val seen = mutable.Set.empty[Int]
        def go(i: Int): Unit = bodies(i).callees.foreach(c =>
          if ((all || !kept(c)) && seen.add(c)) go(c)
        )
        go(from)
        seen
      }
      val reached = Array.tabulate(n)(reach(_))
      val onCycle = (0 until n).filter(i => !kept(i) && reached(i)(i))
      onCycle.foreach { i =>
        assertFalse(at(i) + " is on a cycle", able(i))
        bodies(i).callees.foreach(poll)
      }

      // Work up to the next poll
      if (onCycle.isEmpty) {
        val work = mutable.Map.empty[Int, Int]
        def run(i: Int): Int =
          if (kept(i)) 0
          else work.getOrElseUpdate(i, bodies(i).work(run))
        // Those that a poll could take work off, on the way to most of it
        def relievable(critical: Array[Int]): Boolean = critical.exists(i =>
          run(i) > 0 && (able(i) || relievable(bodies(i).criticalCallees(run)))
        )
        (0 until n).foreach { i =>
          val body = bodies(i)
          if (able(i) && body.work(run) > budget) {
            overBudget += 1
            assertFalse(at(i), relievable(body.criticalCallees(run)))
          }
          val (after, critical) =
            body.workAfter(c => c == i || reach(c, all = true)(i), run)
          if (after > 0) returns += 1
          if (after > budget / 2) assertFalse(at(i), relievable(critical))
        }
      }
    }
    assertTrue(s"$overBudget $returns", overBudget > 100 && returns > 100)
  }

  @Test def methodsOfProgram(): Unit = {
    val source = Map(
      "Main.scala" ->
        """|import scala.scalanative.unsafe._
           |@extern object C { def external(a: CInt): CInt = extern }
           |trait Node { def eval(depth: Int): Int }
           |class Leaf(v: Int) extends Node { @noinline def eval(depth: Int): Int = v + depth }
           |class Add(a: Node, b: Node) extends Node {
           |  @noinline def eval(depth: Int): Int = a.eval(depth + 1) + b.eval(depth + 1)
           |}
           |class Lazy[A](f: A => A) { @noinline def next(a: A): A = f(a) }
           |object Main {
           |  var step: Lazy[String] = null
           |  @noinline def callback(a: CInt): CInt = { val n: Int = a; if (n > 100) { println(n); n } else { print(n); call(pointer, n + 1) } }
           |  @noinline def call(f: CFuncPtr1[CInt, CInt], a: CInt): CInt = f(a) + (if (a > 5) 1 else 2)
           |  val pointer: CFuncPtr1[CInt, CInt] = CFuncPtr1.fromScalaFunction((a: CInt) => callback(a))
           |  @noinline def leaf(a: Int, b: Int): Int = { println(a); if (a > b) a * 31 + b else b * 17 - a }
           |  @noinline def chain(a: Int): Int = other(a, 3) + other(a, 4) + other(a, 5)
           |  @noinline def other(a: Int, b: Int): Int = if (a > b) box(a * 31).length else box(b).length
           |  @noinline def box(a: Int): Array[Int] = Array(a, a + 1)
           |  @noinline def even(n: Int): Boolean = if (n == 0) true else odd(n - 1)
           |  @noinline def odd(n: Int): Boolean = if (n == 0) false else even(n - 1)
           |  @noinline def self(n: Int): Int = if (n < 2) n else self(n - 1) + self(n - 2)
           |  @noinline def loop(n: Int): Int = { var i = 0; var s = 0; while (i < n) { s += i * s; i += 1 }; s }
           |  @noinline def foreign(n: Int): Int = if (n > 3) box(C.external(n)).length else C.external(n * 7)
           |  @noinline def foreignOnce(n: Int): Int = if (n > 4) box(C.external(n)).length else C.external(n * 5)
           |  @noinline def wayOut(n: Int): Int = if (n == 0) 0 else { val r = wayOut(n - 1); r * foreign(n) }
           |  def main(args: Array[String]): Unit = {
           |    val n = args.length
           |    println(wayOut(n) + foreignOnce(n))
           |    step = new Lazy[String](a => if (a.length > n) a else step.next(a + n))
           |    println(step.next("a") + call(pointer, n))
           |    val tree = new Add(new Leaf(n), new Add(new Leaf(1), new Leaf(2)))
           |    println(chain(n) + self(n) + loop(n) + tree.eval(0) + (if (even(n)) leaf(n, 1) else 2))
           |  }
           |}""".stripMargin
    )
    link("Main", source, _.withGC(GC.helix).withMultithreading(true)) {
      case (config, result) =>
        implicit val platform: PlatformInfo = PlatformInfo(config)
        implicit val meta: Metadata = new Metadata(result, config, Seq.empty)
        val polls = Lower.shouldGenerateGCYieldPoints(_: nir.Defn.Define)
        val all = result.defns.collect {
          case defn: nir.Defn.Define if polls(defn) => defn.name
        }.toSet
        val redundant = HelixEntryPolls.redundant(polls)
        assertEquals(redundant, HelixEntryPolls.redundant(polls))
        assertTrue(redundant.forall {
          case name: nir.Global.Member => all(name)
          case _                       => false
        })
        def named(
            methods: Iterable[nir.Global],
            owner: String,
            method: String
        ) =
          methods.exists {
            case nir.Global.Member(o, sig) =>
              o.id == owner && (sig.unmangled match {
                case nir.Sig.Method(id, _, _) => id == method
                case _                        => false
              })
            case _ => false
          }
        def canPoll(owner: String, method: String) = named(all, owner, method)
        def kept(owner: String, method: String) =
          named(all.filterNot(redundant), owner, method)
        assertTrue("self", kept("Main$", "self"))
        // Its back edge polls
        assertFalse("loop", kept("Main$", "loop"))
        assertTrue("even or odd", kept("Main$", "even") || kept("Main$", "odd"))
        assertTrue("eval", kept("Add", "eval"))
        // Closed by foreign code, or a function in a field
        assertTrue("callback", kept("Main$", "callback"))
        assertTrue("step", kept("Main$", "main$$anonfun$1"))
        // Each frame of the recursion has yet to call it
        assertTrue("foreign", kept("Main$", "foreign"))
        assertTrue("foreignOnce", canPoll("Main$", "foreignOnce"))
        assertFalse("foreignOnce", kept("Main$", "foreignOnce"))
        assertFalse("chain", kept("Main$", "chain"))
        assertFalse("other", kept("Main$", "other"))
        assertTrue(redundant.nonEmpty)
    }
  }
}

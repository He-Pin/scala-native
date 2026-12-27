// SPDX-License-Identifier: Apache-2.0
// Licensed to the Apache Software Foundation (ASF) under one or more
// contributor license agreements.  See the NOTICE file distributed with
// this work for additional information regarding copyright ownership.
// The ASF licenses this file to You under the Apache License, Version 2.0
// (the "License"); you may not use this file except in compliance with
// the License.  You may obtain a copy of the License at
//
//    http://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software
// distributed under the License is distributed on an "AS IS" BASIS,
// WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
// See the License for the specific language governing permissions and
// limitations under the License.

// scalafmt: {maxColumn = 160}
package scala.scalanative
package codegen

import scala.collection.mutable

import scalanative.linker.{ReachabilityAnalysis, ScopeRef}

/** Methods that need no safepoint poll at their entry.
 *
 *  A thread has to reach a poll within a bounded amount of work. Polls on the back edges of loops take care of loops; the poll at the entry of a method is
 *  there for recursion, and for long chains of calls. Most methods are part of neither, yet each pays for a load, a test, a branch and a cold path that keeps
 *  every reference of the frame alive.
 *
 *  The program is closed, so this looks at the whole call graph and keeps an entry poll
 *    - on every cycle of calls, in the larger methods if there is a choice, as it costs the small ones most, and
 *    - wherever a method could otherwise run more than `Budget` instructions on some path, its callees without a poll included.
 *
 *  A loop counts as the most that may run between two of its polls, which its back edge has unless the loop is short. A foreign function counts as a fixed
 *  amount: a poll of its caller would not bound its time either. That a foreign function may call back is only known of calls through a pointer: with any
 *  other, what follows it on the way out of a recursion is held to the larger of the two budgets.
 *
 *  A method that is reachable in a way the graph does not show keeps its poll: through its address, an exported symbol, the runtime or a structural type. If it
 *  has none, as generated methods and very small ones, those that it calls keep theirs. So a cycle through such a call, or foreign code, has a poll as well.
 */
private[codegen] object HelixEntryPolls {

  /** NIR instructions a method may run between two polls: tens of microseconds */
  final val Budget = 65536

  /** The same for the way back out of a recursion, on which no entry is passed: for the methods that each of its frames has yet to call */
  final val ReturnBudget = 2048

  /** What the loop poll pass of the plugin lets a loop run without a poll */
  private final val LoopWork = 8192

  /** Iterations that it allows a loop at least, however long they are */
  private final val LoopStride = 16

  /** Assumed of a foreign function: too much for the way out of a recursion, as such a call can take long and happens in each of its frames */
  private final val ExternWork = ReturnBudget + 1

  /** Steps to spend on finding out if a method closes a cycle */
  private final val CycleSearch = 16384

  /** Calls to follow in search of a better place for a poll */
  private final val MaxDepth = 256

  /** The blocks of a method, each after those it leads to, the entry last. Back edges are left out.
   */
  private[codegen] final class Body(
      val weights: Array[Int],
      val calls: Array[Array[Int]],
      val next: Array[Array[Int]]
  ) {
    val size: Int = weights.sum
    val callees: Array[Int] = calls.flatten.distinct

    /** The work on the most expensive path, given that of the callees */
    def work(of: Int => Int): Int = costs(of, weights(_)).last

    /** The callees on that path */
    def criticalCallees(of: Int => Int): Array[Int] =
      callsFrom(weights.length - 1, costs(of, weights(_))).toArray.distinct

    /** The most work that the callees do after a call to one that `recurses`, and those that do it */
    def workAfter(recurses: Int => Boolean, of: Int => Int): (Int, Array[Int]) = {
      lazy val cost = costs(of, _ => 0)
      var most = 0
      var from = -1
      def after(block: Int) = calls(block).drop(calls(block).indexWhere(recurses) + 1)
      calls.indices.foreach { block =>
        if (calls(block).exists(recurses)) {
          val rest = successor(block, cost).fold(0L)(cost(_).toLong)
          val sum = after(block).foldLeft(rest)(_ + of(_)).min(Int.MaxValue).toInt
          if (sum > most) {
            most = sum
            from = block
          }
        }
      }
      if (from < 0) (0, Array.empty[Int])
      else (most, (after(from) ++ successor(from, cost).fold(Array.empty[Int])(callsFrom(_, cost).toArray)).distinct)
    }

    private def successor(block: Int, cost: Array[Int]): Option[Int] =
      if (next(block).isEmpty) None else Some(next(block).maxBy(cost(_)))

    private def callsFrom(from: Int, cost: Array[Int]): Iterator[Int] =
      Iterator
        .iterate(Option(from))(_.flatMap(successor(_, cost)))
        .takeWhile(_.isDefined)
        .flatMap(block => calls(block.get).iterator)

    private def costs(of: Int => Int, own: Int => Int): Array[Int] = {
      val cost = new Array[Int](weights.length)
      weights.indices.foreach { block =>
        var sum = own(block).toLong
        calls(block).foreach(callee => sum += of(callee))
        var most = 0
        next(block).foreach(to => most = most.max(cost(to)))
        cost(block) = (sum + most).min(Int.MaxValue).toInt
      }
      cost
    }
  }

  private[codegen] object Body {

    /** Of blocks in any order, the entry first */
    def apply(
        weights: Array[Int],
        calls: Array[Array[Int]],
        next: Array[Array[Int]]
    ): Body = {
      val back = mutable.HashSet.empty[(Int, Int)]
      val order = mutable.ArrayBuffer.empty[Int]
      val position = Array.fill(weights.length)(-1)
      postOrder(
        next,
        roots = Iterator.single(0),
        onCycle = (from, header) => back += ((from, header))
      ) { block =>
        position(block) = order.length
        order += block
      }
      val loopWork = mutable.LongMap.empty[Int]
      back.foreach {
        case (from, header) =>
          // The blocks of the loop are among these
          val blocks = order.slice(position(from), position(header) + 1)
          val size = if (blocks.exists(calls(_).nonEmpty)) 0 else blocks.map(weights(_)).sum
          loopWork(header) = loopWork.getOrElse(header, LoopWork).max(size.toLong.*(LoopStride).min(Budget).toInt)
      }
      new Body(
        order.map(b => weights(b) + loopWork.getOrElse(b, 0)).toArray,
        order.map(calls(_)).toArray,
        order.map(b => next(b).distinct.filterNot(to => back((b, to))).map(position(_))).toArray
      )
    }

    /** Calls one of the targets */
    def dispatch(targets: Array[Int]): Body = {
      val leaf = Array.empty[Int]
      new Body(
        new Array[Int](targets.length + 1),
        targets.map(Array(_)) :+ leaf,
        targets.map(_ => leaf) :+ targets.indices.toArray
      )
    }
  }

  def redundant(
      polls: nir.Defn.Define => Boolean
  )(implicit meta: Metadata): Set[nir.Global] = {
    implicit val analysis: ReachabilityAnalysis.Result = meta.analysis
    val defns = analysis.defns.iterator
      .collect { case defn: nir.Defn.Define => defn }
      .toArray
      .sortBy(_.name.mangle)
    val indexOf = mutable.HashMap.empty[nir.Global, Int]
    defns.indices.foreach(i => indexOf(defns(i).name) = i)

    val pinned = mutable.BitSet.empty
    def pin(name: nir.Global): Unit = indexOf.get(name).foreach(pinned += _)

    // A call through a method table is a node of its own, shared by all calls
    // of the same method of the same class or trait.
    val dispatchOf = mutable.HashMap.empty[(nir.Global, nir.Sig), Int]
    val dispatchTargets = mutable.ArrayBuffer.empty[Array[Int]]
    // So is a call through a pointer, to any method whose address is taken
    val indirect = defns.length
    val addressed = mutable.BitSet.empty
    dispatchTargets += Array.empty[Int]
    def dispatch(scope: nir.Global, sig: nir.Sig): Option[Int] =
      dispatchOf.get((scope, sig)).orElse {
        ScopeRef.unapply(scope).flatMap { info =>
          val targets = analysis.targets(info, sig).toArray.map(indexOf.getOrElse(_, -1))
          if (targets.contains(-1)) {
            addressed ++= targets.filter(_ >= 0)
            None
          } else {
            val id = defns.length + dispatchTargets.length
            dispatchTargets += targets.sorted
            dispatchOf((scope, sig)) = id
            Some(id)
          }
        }
      }

    // Lowering calls these on its own
    Lower.depends(meta.platform).foreach(pin)
    // Methods looked up in a table, and the node of their targets
    val methods = mutable.LongMap.empty[Int]
    val addresses = new nir.Traverse {
      override def onVal(value: nir.Val): Unit = value match {
        case nir.Val.Global(name, _) => indexOf.get(name).foreach(addressed += _)
        case nir.Val.Local(id, _)    => methods.get(id.id).foreach(addressed += _)
        case _                       => super.onVal(value)
      }
    }
    // The proxies of structural types call these
    analysis.dynimpls.foreach(name => addresses.onVal(nir.Val.Global(name, nir.Type.Ptr)))
    analysis.defns.foreach {
      case _: nir.Defn.Define => ()
      case defn               => addresses.onDefn(defn)
    }

    val mayDrop = defns.map(polls)
    val loopsWithoutPoll = mutable.BitSet.empty

    def bodyOf(defn: nir.Defn.Define): Body = {
      val mayPoll = mayDrop(indexOf(defn.name))
      val blockOf = mutable.LongMap.empty[Int]
      // Backward jumps poll, if the method has polls at all
      var jumps, loopWithoutPoll = false
      defn.insts.foreach {
        case nir.Inst.Label(id, _) => blockOf(id.id) = blockOf.size
        case _                     => ()
      }
      val weights = new Array[Int](blockOf.size)
      val calls = Array.fill(blockOf.size)(mutable.ArrayBuffer.empty[Int])
      val next = Array.fill(blockOf.size)(mutable.ArrayBuffer.empty[Int])
      var block = 0
      val edges = new nir.Traverse {
        override def onNext(to: nir.Next): Unit = to match {
          case nir.Next.Label(id, _) =>
            if (blockOf(id.id) <= block && !jumps) loopWithoutPoll = true
            next(block) += blockOf(id.id)
          case nir.Next.Case(_, to)   => onNext(to)
          case nir.Next.Unwind(_, to) => onNext(to)
          case nir.Next.None          => ()
        }
      }
      methods.clear()
      // A block may come before the one that looks up what it calls
      defn.insts.foreach {
        case nir.Inst.Let(id, nir.Op.Method(obj, sig), _) =>
          obj.ty match {
            case ty: nir.Type.RefKind => dispatch(ty.className, sig).foreach(methods(id.id) = _)
            case _                    => ()
          }
        case _ => ()
      }
      if (defn.attrs.isExtern) pin(defn.name)
      defn.insts.foreach { inst =>
        inst match {
          case nir.Inst.Label(id, _)                                 => block = blockOf(id.id)
          case nir.Inst.Let(_, _: nir.Op.Method, unwind)             => addresses.onNext(unwind)
          case nir.Inst.Let(_, nir.Op.Call(_, callee, args), unwind) =>
            args.foreach(addresses.onVal)
            addresses.onNext(unwind)
            callee match {
              case nir.Val.Global(name, _) =>
                indexOf.get(name) match {
                  case Some(node) => calls(block) += node
                  case None       => if (!isBounded(name)) weights(block) += ExternWork
                }
              case nir.Val.Local(id, _) if methods.contains(id.id) =>
                calls(block) += methods(id.id)
              case _ =>
                calls(block) += indirect
                weights(block) += ExternWork
            }
          case _ => addresses.onInst(inst)
        }
        weights(block) += 1
        jumps = mayPoll && inst.isInstanceOf[nir.Inst.Jump]
        edges.onInst(inst)
      }
      if (loopWithoutPoll) loopsWithoutPoll += indexOf(defn.name)
      Body(weights, calls.map(_.toArray), next.map(_.toArray))
    }

    val methodBodies = defns.map(bodyOf)
    dispatchTargets(0) = addressed.toArray
    val bodies = methodBodies ++ dispatchTargets.map(Body.dispatch)
    pinned ++= addressed
    val called = mutable.BitSet.empty
    bodies.foreach(called ++= _.callees)
    val kept = select(
      bodies,
      canPoll = i => i < defns.length && mayDrop(i),
      pinned = i => pinned(i) || !called(i),
      repeats = loopsWithoutPoll(_),
      budget = Budget,
      returnBudget = ReturnBudget
    )
    defns.indices.iterator.collect { case i if mayDrop(i) && !kept(i) => defns(i).name: nir.Global }.toSet
  }

  /** The nodes of a call graph that poll at their entry.
   *
   *  Every cycle with a node that can poll goes through one that does. All calls that lead out of a cycle without such a node are to nodes that poll. The work
   *  of a node, which includes that of its callees without a poll, exceeds the budget only where no further poll would help. The same holds for `returnBudget`
   *  and the work that the callees do after a call that may recurse. The work that a callee does after its poll is not included.
   *
   *  `pinned` nodes are called in ways that the graph does not show, any number of times. `repeats` tells if a node calls others in a loop without a poll.
   *  Where such a node cannot poll, those that it calls do.
   */
  private[codegen] def select(
      bodies: Array[Body],
      canPoll: Int => Boolean,
      pinned: Int => Boolean,
      repeats: Int => Boolean,
      budget: Int,
      returnBudget: Int
  ): collection.BitSet = {
    val kept = mutable.BitSet.empty
    val callees = bodies.map(_.callees)
    kept ++= spread(bodies, canPoll, pinned, repeats)
    breakCycles(bodies, node => canPoll(node) && !kept(node), kept)

    // Work of a finished node, 0 for the callers of one that polls
    val work = new Array[Int](bodies.length)
    val workOf = (node: Int) => if (kept(node)) 0 else work(node)

    // Takes work off these callees: with a poll in the one that does most, but
    // not if that is in turn from a single one of its callees.
    def relieve(critical: Array[Int]): Boolean = {
      val entered = mutable.HashSet.empty[Int]
      def sorted(callees: Array[Int]): Array[Int] =
        callees.filter(workOf(_) > 0).sortBy(callee => (-workOf(callee), callee))
      def place(node: Int, depth: Int): Boolean = entered.add(node) && {
        val before = work(node)
        // Its callees may have got a poll since it was finished
        work(node) = bodies(node).work(workOf)
        work(node) < before || {
          val critical = if (depth < MaxDepth) sorted(bodies(node).criticalCallees(workOf)) else Array.empty[Int]
          val done =
            if (!canPoll(node)) critical.exists(place(_, depth + 1))
            else {
              if (!critical.headOption.exists(callee => workOf(callee).toLong * 4 >= before.toLong * 3 && place(callee, depth + 1))) kept += node
              true
            }
          if (done) work(node) = bodies(node).work(workOf)
          done
        }
      }
      sorted(critical).exists(place(_, 0))
    }

    val component = components(callees)
    // Callees first. This is a graph without cycles, but for those that cannot
    // have a poll.
    postOrder(callees.map(_.filterNot(kept)), bodies.indices.iterator, onCycle = (_, _) => ()) { node =>
      val body = bodies(node)
      val recurses = (callee: Int) => component(callee) == component(node)
      // Leave it to the callers of a node that cannot poll, like a dispatch
      while (canPoll(node) && body.work(workOf) > budget && relieve(body.criticalCallees(workOf))) {}
      var after = body.workAfter(recurses, workOf)
      while (after._1 > returnBudget && relieve(after._2)) after = body.workAfter(recurses, workOf)
      work(node) = body.work(workOf)
    }
    kept
  }

  /** The nodes that poll as something calls them that the graph does not show, or that has no poll of its own on the way */
  private def spread(
      bodies: Array[Body],
      canPoll: Int => Boolean,
      pinned: Int => Boolean,
      repeats: Int => Boolean
  ): mutable.BitSet = {
    val spread = mutable.BitSet.empty
    val stack = mutable.ArrayBuffer.empty[Int]
    def add(node: Int): Unit = if (spread.add(node) && !canPoll(node)) stack += node

    // What a cycle without a poll calls may run any number of times
    val silent = bodies.indices.map(node => if (canPoll(node)) Array.empty[Int] else bodies(node).callees.filterNot(canPoll)).toArray
    val cyclic = onCycles(silent)
    bodies.indices.foreach { node =>
      if (pinned(node)) add(node)
      if (repeats(node) || cyclic(node)) bodies(node).callees.foreach(add)
    }
    while (stack.nonEmpty) bodies(stack.remove(stack.length - 1)).callees.foreach(add)
    spread.filter(canPoll)
  }

  /** The same number for the nodes that are on a cycle together, and another for each node that is on none */
  private def components(edges: Array[Array[Int]]): Array[Int] = {
    val order = mutable.ArrayBuffer.empty[Int]
    postOrder(edges, edges.indices.iterator, onCycle = (_, _) => ())(order += _)
    val component = new Array[Int](edges.length)
    var root = 0
    val roots = order.reverseIterator.map { node => root = node; node }
    postOrder(reversed(edges), roots, onCycle = (_, _) => ())(component(_) = root)
    component
  }

  /** Whether each node is on a cycle */
  private def onCycles(edges: Array[Array[Int]]): Array[Boolean] = {
    val component = components(edges)
    edges.indices.map(node => edges(node).exists(component(_) == component(node))).toArray
  }

  private def reversed(edges: Array[Array[Int]]): Array[Array[Int]] = {
    val reversed = Array.fill(edges.length)(mutable.ArrayBuffer.empty[Int])
    edges.indices.foreach(node => edges(node).foreach(reversed(_) += node))
    reversed.map(_.toArray)
  }

  /** Adds enough of the `candidates` to `kept` for all cycles that have one.
   *
   *  Goes through them from the smallest on, and leaves out each that closes no cycle with those left out before.
   */
  private def breakCycles(
      bodies: Array[Body],
      candidates: Int => Boolean,
      kept: mutable.BitSet
  ): Unit = {
    // Of the nodes that do not poll yet
    val edges = bodies.indices.map(node => if (kept(node)) Array.empty[Int] else bodies(node).callees.filterNot(kept)).toArray
    val component = components(edges)
    val within = edges.indices.map(node => edges(node).filter(component(_) == component(node))).toArray
    val callers = reversed(within)
    val seen, target = Array.fill(bodies.length)(-1)
    val open = bodies.indices.map(!candidates(_)).toArray
    val stack = mutable.ArrayBuffer.empty[Int]
    bodies.indices.filter(node => candidates(node) && within(node).nonEmpty).sortBy(node => (bodies(node).size, node)).foreach { node =>
      callers(node).foreach(target(_) = node)
      target(node) = node
      var steps = 0
      var cycle = within(node).contains(node)
      stack.clear()
      stack += node
      while (!cycle && stack.nonEmpty) {
        val callees = within(stack.remove(stack.length - 1))
        steps += callees.length
        cycle = steps > CycleSearch
        callees.foreach { callee =>
          if (open(callee) && seen(callee) != node) {
            seen(callee) = node
            stack += callee
            if (target(callee) == node) cycle = true
          }
        }
      }
      if (cycle) kept += node else open(node) = true
    }
  }

  /** Calls `finish` on the nodes reached, on successors before their predecessors, and `onCycle` on edges to a node that is not finished.
   */
  private def postOrder(
      edges: Array[Array[Int]],
      roots: Iterator[Int],
      onCycle: (Int, Int) => Unit
  )(finish: Int => Unit): Unit = {
    val state = new Array[Byte](edges.length)
    val next = new Array[Int](edges.length)
    val stack = mutable.ArrayBuffer.empty[Int]
    def visit(node: Int): Unit = {
      state(node) = 1
      stack += node
    }
    roots.foreach { root =>
      if (state(root) == 0) visit(root)
      while (stack.nonEmpty) {
        val node = stack.last
        if (next(node) < edges(node).length) {
          val to = edges(node)(next(node))
          next(node) += 1
          if (state(to) == 1) onCycle(node, to)
          else if (state(to) == 0) visit(to)
        } else {
          stack.remove(stack.length - 1)
          state(node) = 2
          finish(node)
        }
      }
    }
  }

  /** Functions outside of the program that take a short time and call nothing */
  private def isBounded(callee: nir.Global): Boolean =
    HelixLoweringAnalysis.isReadOnlySafepointFreeIntrinsic(callee) || (callee match {
      case nir.Global.Member(_, sig) =>
        sig.unmangled match {
          case nir.Sig.Extern(name) => name.startsWith("llvm.") && !name.startsWith("llvm.mem")
          case _                    => false
        }
      case _ => false
    })
}

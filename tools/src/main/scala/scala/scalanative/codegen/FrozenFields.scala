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

package scala.scalanative
package codegen

import scala.collection.mutable

import scalanative.linker.{FieldRef, ReachabilityAnalysis}

/** Reads each field that no longer changes once, where the compiler of the back
 *  end has to read it again after every call.
 *
 *  A field is frozen if all of its stores are to an object under construction:
 *  one the method has just allocated, or the receiver of a constructor, or of a
 *  method that is only called on such objects. A method that is none of these
 *  and does not store to the field itself then finds the same value in it each
 *  time. It could only see it change if it had got hold of the object before
 *  the constructor was done, and waited for that. A program may not rely on
 *  this for a `final` field, so only these count, and the fields of String,
 *  which are specified as such. Even then, those that a constructor stores to
 *  after it has given the object away do not count. One that calls something
 *  which hands on the module under construction by its name is not seen.
 *
 *  The program is closed, so this looks at all stores there are. A field whose
 *  address is taken is not frozen, nor are those of reference objects, which
 *  the collector clears.
 */
private[codegen] final class FrozenFields(
    fields: collection.Set[nir.Global],
    initializers: collection.Set[nir.Global],
    nonNull: nir.Global.Member => Boolean
) {
  import FrozenFields._

  def contains(field: nir.Global): Boolean = fields.contains(field)

  def isInitializer(method: nir.Global): Boolean = initializers.contains(method)

  /** Drops the loads of `defn` that find the value of an earlier one, and moves
   *  those that a loop repeats in front of it.
   */
  def reuse(defn: nir.Defn.Define): nir.Defn.Define =
    if (isInitializer(defn.name)) defn
    else {
      var loads = 0
      defn.insts.foreach {
        case nir.Inst.Let(_, load: nir.Op.Fieldload, _)
            if fields.contains(load.name) =>
          loads += 1
        case _ => ()
      }
      if (loads == 0) defn
      else
        new Method(defn.insts.toArray, fields.contains, nonNull).result
          .fold(defn)(insts => defn.copy(insts = insts)(defn.pos))
    }
}

private[codegen] object FrozenFields {

  private val ReferenceObjects = "java.lang.ref."

  /** What a method does something to */
  private sealed trait Target
  private case object Fresh extends Target
  private case object Receiver extends Target
  private case object Other extends Target

  /** What the locals of a method stand for. A parameter of a label is what all
   *  jumps pass for it.
   */
  private def targetsOf(insts: Seq[nir.Inst]): nir.LocalMap[Target] = {
    val targets = nir.LocalMap.empty[Target]
    val params = nir.LocalMap.empty[Seq[nir.Val.Local]]
    var changed = false

    // Goes from unknown to known, and from there to something else
    def meet(id: nir.Local, target: Target): Unit = {
      val now = targets.get(id).fold(target) { was =>
        if (was eq target) was
        else if ((was eq Other) || (target eq Other)) Other
        else Receiver
      }
      if (!targets.get(id).contains(now)) {
        targets(id) = now
        changed = true
      }
    }
    def pass(id: nir.Local, value: nir.Val): Unit = value match {
      case nir.Val.Local(from, _) => targets.get(from).foreach(meet(id, _))
      case _                      => meet(id, Other)
    }
    def leave(next: nir.Next): Unit = next match {
      case nir.Next.Label(id, args) =>
        params
          .get(id)
          .foreach(_.zip(args).foreach {
            case (param, arg) => pass(param.id, arg)
          })
      case nir.Next.Case(_, next)     => leave(next)
      case nir.Next.Unwind(exc, next) =>
        meet(exc.id, Other)
        leave(next)
      case nir.Next.None => ()
    }

    insts.foreach {
      case nir.Inst.Label(id, args) if args.nonEmpty => params(id) = args
      case _                                         => ()
    }
    insts.headOption.foreach {
      case nir.Inst.Label(_, receiver +: others) =>
        targets(receiver.id) = Receiver
        others.foreach(other => targets(other.id) = Other)
      case _ => ()
    }
    var again = true
    while (again) {
      changed = false
      insts.foreach {
        case nir.Inst.Let(n, op, unwind) =>
          op match {
            case _: nir.Op.Classalloc => meet(n, Fresh)
            case nir.Op.Copy(value)   => pass(n, value)
            case nir.Op.As(_, value)  => pass(n, value)
            case _                    => meet(n, Other)
          }
          leave(unwind)
        case nir.Inst.Jump(next)          => leave(next)
        case nir.Inst.If(_, thenp, elsep) =>
          leave(thenp)
          leave(elsep)
        case nir.Inst.Switch(_, default, cases) =>
          leave(default)
          cases.foreach(leave)
        case nir.Inst.Throw(_, unwind)    => leave(unwind)
        case nir.Inst.Unreachable(unwind) => leave(unwind)
        case _                            => ()
      }
      again = changed
    }
    targets
  }

  def apply(
      nonNull: nir.Global.Member => Boolean
  )(implicit analysis: ReachabilityAnalysis.Result): FrozenFields = {
    val stored = mutable.HashSet.empty[nir.Global]
    val changing = mutable.HashSet.empty[nir.Global]
    // The fields that a method stores to in its receiver
    val storedInReceiver =
      mutable.HashMap.empty[nir.Global, mutable.Set[nir.Global]]
    // The methods that it calls on its receiver
    val calledOnReceiver =
      mutable.HashMap.empty[nir.Global, mutable.Set[nir.Global]]
    val called = mutable.HashSet.empty[nir.Global]
    val calledOnOther = mutable.HashSet.empty[nir.Global]
    val looked = mutable.HashSet.empty[nir.Sig]

    val addresses = new nir.Traverse {
      override def onVal(value: nir.Val): Unit = value match {
        case nir.Val.Global(name, _) => calledOnOther += name
        case _                       => super.onVal(value)
      }
    }

    analysis.defns.foreach {
      case defn: nir.Defn.Define =>
        val targets = targetsOf(defn.insts)
        def target(value: nir.Val): Target = value match {
          case nir.Val.Local(id, _) => targets.get(id).getOrElse(Other)
          case _                    => Other
        }
        def add(
            to: mutable.HashMap[nir.Global, mutable.Set[nir.Global]],
            name: nir.Global
        ): Unit =
          to.getOrElseUpdate(defn.name, mutable.HashSet.empty) += name

        defn.insts.foreach {
          case nir.Inst.Let(_, op, unwind) =>
            op match {
              case nir.Op.Fieldstore(_, obj, name, _) =>
                stored += name
                target(obj) match {
                  case Fresh    => ()
                  case Receiver => add(storedInReceiver, name)
                  case Other    => changing += name
                }
              case nir.Op.Field(_, name)    => changing += name
              case nir.Op.Method(_, sig)    => looked += sig
              case nir.Op.Dynmethod(_, sig) => looked += sig
              case _                        => ()
            }
            op match {
              case nir.Op.Call(_, nir.Val.Global(callee, _), args) =>
                called += callee
                args.headOption.fold[Target](Other)(target) match {
                  case Fresh    => ()
                  case Receiver => add(calledOnReceiver, callee)
                  case Other    => calledOnOther += callee
                }
                args.foreach(addresses.onVal(_))
              case _ => addresses.onOp(op)
            }
            addresses.onNext(unwind)
          case inst => addresses.onInst(inst)
        }
      case defn => addresses.onDefn(defn)
    }
    analysis.entries.foreach(calledOnOther += _)
    analysis.dynimpls.foreach(calledOnOther += _)

    def isConstructor(name: nir.Global): Boolean = name match {
      case nir.Global.Member(_, sig) => sig.isCtor
      case _                         => false
    }

    // Constructors that nothing calls are those of modules
    val initializers = mutable.HashSet.empty[nir.Global]
    val rejected = mutable.ArrayBuffer.empty[nir.Global]
    analysis.defns.foreach {
      case defn: nir.Defn.Define =>
        val name = defn.name
        if (!calledOnOther(name) && (isConstructor(name) ||
            called(name) && !looked(name.sig) && !defn.attrs.isExtern))
          initializers += name
        else rejected += name
      case _ => ()
    }
    var next = 0
    while (next < rejected.length) {
      calledOnReceiver
        .get(rejected(next))
        .foreach(_.foreach { callee =>
          if (initializers.remove(callee)) rejected += callee
        })
      next += 1
    }
    storedInReceiver.foreach {
      case (method, names) => if (!initializers(method)) changing ++= names
    }

    val fields = stored.filter {
      case name @ FieldRef(owner, field) =>
        !changing(name) && !field.attrs.isVolatile &&
          (field.attrs.isFinal || owner.name == nir.Rt.String.name) &&
          !owner.name.top.id.startsWith(ReferenceObjects)
      case _ => false
    }
    val storedLate = new Escapes(initializers, fields, calledOnReceiver).stored
    new FrozenFields(fields.filterNot(storedLate), initializers, nonNull)
  }

  /** Finds the fields that are stored to after the constructor has given the
   *  object to something else. Another thread may then rely on it to see the
   *  value at some time, for example if the constructor starts that thread.
   */
  private final class Escapes(
      initializers: collection.Set[nir.Global],
      fields: collection.Set[nir.Global],
      calledOnReceiver: collection.Map[nir.Global, collection.Set[nir.Global]]
  )(implicit analysis: ReachabilityAnalysis.Result) {
    private val callers = mutable.HashMap.empty[nir.Global, List[nir.Global]]
    for {
      (caller, callees) <- calledOnReceiver if initializers(caller)
      callee <- callees
    } callers(callee) = caller :: callers.getOrElse(callee, Nil)

    private def addWith(
        to: mutable.Set[nir.Global],
        name: nir.Global,
        others: nir.Global => Iterable[nir.Global]
    ): Unit = {
      val todo = mutable.ArrayBuffer(name)
      while (todo.nonEmpty) {
        val name = todo.remove(todo.length - 1)
        if (to.add(name)) todo ++= others(name)
      }
    }

    // Initializers that give away their receiver, and those that may start
    // after that
    private val giving = mutable.HashSet.empty[nir.Global]
    private val startedLate = mutable.HashSet.empty[nir.Global]
    private val storedLate = mutable.HashSet.empty[nir.Global]

    val stored: collection.Set[nir.Global] = {
      val methods = analysis.defns.collect {
        case defn: nir.Defn.Define if constructs(defn) => new Method(defn)
      }
      methods.foreach { method =>
        if (initializers(method.name) && method.givesReceiver)
          addWith(giving, method.name, callers.getOrElse(_, Nil))
      }
      methods.foreach(_.look())
      methods.foreach { method =>
        if (startedLate(method.name)) storedLate ++= method.storedInReceiver
      }
      storedLate
    }

    private def constructs(defn: nir.Defn.Define): Boolean =
      initializers(defn.name) || defn.insts.exists {
        case nir.Inst.Let(_, _: nir.Op.Classalloc, _) => true
        case _                                        => false
      }

    private final class Method(defn: nir.Defn.Define) {
      private val targets = targetsOf(defn.insts)
      private val copies = nir.LocalMap.empty[nir.Local]
      private val params = nir.LocalMap.empty[Seq[nir.Val.Local]]
      defn.insts.foreach {
        case nir.Inst.Label(id, args) if args.nonEmpty => params(id) = args
        case nir.Inst.Let(n, nir.Op.Copy(nir.Val.Local(id, _)), _) =>
          copies(n) = id
        case nir.Inst.Let(n, nir.Op.As(_, nir.Val.Local(id, _)), _) =>
          copies(n) = id
        case _ => ()
      }

      def name: nir.Global = defn.name

      private def objectOf(value: nir.Val): Option[nir.Local] = value match {
        case nir.Val.Local(id, _) if targets.get(id).exists(_ ne Other) =>
          var current = id
          while (copies.contains(current)) current = copies(current)
          Some(current)
        case _ => None
      }

      /** What a jump passes for the parameters of a label */
      private def passed(next: nir.Next): Seq[(nir.Local, nir.Val)] =
        next match {
          case nir.Next.Label(id, args) =>
            params.get(id).fold(Seq.empty[(nir.Local, nir.Val)]) {
              _.map(_.id).zip(args)
            }
          case nir.Next.Case(_, next)   => passed(next)
          case nir.Next.Unwind(_, next) => passed(next)
          case nir.Next.None            => Seq.empty
        }

      private def isFollowed(param: nir.Local): Boolean =
        targets.get(param).exists(_ ne Other)

      // Locals that may stand for the same object, each with all of these
      private val same = nir.LocalMap.empty[Set[nir.Local]]
      locally {
        val passes = new nir.Traverse {
          override def onNext(next: nir.Next): Unit = passed(next).foreach {
            case (param, arg) if isFollowed(param) =>
              objectOf(arg).foreach { obj =>
                val all = sameAs(obj) ++ sameAs(param)
                if (all.size > sameAs(obj).size) all.foreach(same(_) = all)
              }
            case _ => ()
          }
        }
        defn.insts.foreach(passes.onInst(_))
      }

      private def sameAs(id: nir.Local): Set[nir.Local] =
        same.get(id).getOrElse(Set(id))

      private def isReceiver(id: nir.Local): Boolean =
        targets.get(id).contains(Receiver)

      def storedInReceiver: Seq[nir.Global] = defn.insts.collect {
        case nir.Inst.Let(_, nir.Op.Fieldstore(_, obj, name, _), _)
            if fields(name) && objectOf(obj).exists(isReceiver) =>
          name
      }

      /** Calls `f` with each object that an instruction gives away, be it only
       *  to a parameter of a label that may stand for something else.
       */
      private def giveAway(inst: nir.Inst)(f: nir.Local => Unit): Unit = {
        val all = new nir.Traverse {
          override def onVal(value: nir.Val): Unit = value match {
            case _: nir.Val.Local => objectOf(value).foreach(f)
            case _                => super.onVal(value)
          }
          override def onNext(next: nir.Next): Unit = passed(next).foreach {
            case (param, arg) => if (!isFollowed(param)) onVal(arg)
          }
        }
        inst match {
          case nir.Inst.Let(_, op, unwind) =>
            op match {
              case nir.Op.Fieldstore(_, _, _, value) => all.onVal(value)
              case nir.Op.Call(_, nir.Val.Global(callee, _), obj +: args)
                  if initializers(callee) =>
                if (giving(callee)) all.onVal(obj)
                args.foreach(all.onVal(_))
              case _: nir.Op.Fieldload | _: nir.Op.Copy | _: nir.Op.As |
                  _: nir.Op.Is | _: nir.Op.Comp | _: nir.Op.Method =>
                ()
              case _ => all.onOp(op)
            }
            all.onNext(unwind)
          case _: nir.Inst.Label => ()
          case _                 => all.onInst(inst)
        }
      }

      def givesReceiver: Boolean = {
        var found = false
        defn.insts.foreach(giveAway(_)(id => found ||= isReceiver(id)))
        found
      }

      /** Notes each store to an object, and each call of an initializer on it,
       *  that may come after it was given away.
       */
      def look(): Unit = {
        val startOf = nir.LocalMap.empty[Int]
        val insts = defn.insts.toArray
        insts.indices.foreach { i =>
          insts(i) match {
            case label: nir.Inst.Label => startOf(label.id) = i
            case _                     => ()
          }
        }
        // By where a block starts
        val before = mutable.LongMap.empty[Set[nir.Local]]
        // The first goes first, as most jumps lead further down
        val todo = mutable.BitSet(0)
        before(0) = Set.empty
        def reach(next: nir.Next, away: Set[nir.Local]): Unit =
          if (next ne nir.Next.None) {
            val received = passed(next).foldLeft(away) {
              case (all, (param, arg)) =>
                if (objectOf(arg).exists(away)) all + param else all - param
            }
            val start = startOf(next.id)
            val all = before.get(start).fold(received)(_ ++ received)
            if (!before.get(start).contains(all)) {
              before(start) = all
              todo += start
            }
          }
        while (todo.nonEmpty) {
          val start = todo.head
          todo -= start
          var away = before(start)
          var i = start + 1
          var done = false
          while (!done && i < insts.length) {
            insts(i) match {
              // Another object with each iteration of a loop
              case nir.Inst.Let(n, _: nir.Op.Classalloc, _) => away -= n
              case nir.Inst.Let(_, nir.Op.Fieldstore(_, obj, name, _), _) =>
                if (fields(name) && objectOf(obj).exists(away))
                  storedLate += name
              case nir.Inst.Let(
                    _,
                    nir.Op.Call(_, nir.Val.Global(callee, _), obj +: args),
                    _
                  ) if initializers(callee) && objectOf(obj).exists { id =>
                    away(id) || args.exists(objectOf(_).exists(sameAs(id)))
                  } =>
                addWith(
                  startedLate,
                  callee,
                  calledOnReceiver.getOrElse(_, Nil).filter(initializers(_))
                )
              case _ => ()
            }
            giveAway(insts(i))(id => away ++= sameAs(id))
            insts(i) match {
              case nir.Inst.Let(_, _, unwind)   => reach(unwind, away)
              case nir.Inst.Jump(next)          => reach(next, away)
              case nir.Inst.If(_, thenp, elsep) =>
                reach(thenp, away)
                reach(elsep, away)
              case nir.Inst.LinktimeIf(_, thenp, elsep) =>
                reach(thenp, away)
                reach(elsep, away)
              case nir.Inst.Switch(_, default, cases) =>
                reach(default, away)
                cases.foreach(reach(_, away))
              case nir.Inst.Throw(_, unwind)    => reach(unwind, away)
              case nir.Inst.Unreachable(unwind) => reach(unwind, away)
              case _                            => ()
            }
            done = insts(i).isInstanceOf[nir.Inst.Cf]
            i += 1
          }
        }
      }
    }
  }

  /** The part of a block up to and including an instruction that may throw to a
   *  handler, as what follows it does not dominate the handler. What such an
   *  instruction yields, and shows, belongs to the node after it.
   */
  private final class Node(
      val from: Int,
      val end: Int,
      afterThrowing: Boolean,
      mayThrow: Boolean
  ) {
    val first = if (afterThrowing) from - 1 else from
    val last = if (mayThrow) end - 1 else end
    val succs = new mutable.ArrayBuffer[Int](2)
    val preds = new mutable.ArrayBuffer[Int](2)
    // In the dominator tree
    var parent = -1
    val children = new mutable.ArrayBuffer[Int](2)
    var enter = 0
    var leave = 0
    // Loads moved here from a loop that this leads to
    val moved = new mutable.ArrayBuffer[nir.Inst.Let](0)
  }

  /** The object, the field and the type that it is read as */
  private type Key = (nir.Local, nir.Global.Member, nir.Type)

  private final class Method(
      insts: Array[nir.Inst],
      isFrozen: nir.Global => Boolean,
      isNonNull: nir.Global.Member => Boolean
  ) {
    private val nodes = mutable.ArrayBuffer.empty[Node]
    private val nodeOfLabel = nir.LocalMap.empty[Int]
    // The node that defines a local, none if a handler receives it
    private val definedIn = nir.LocalMap.empty[Int]
    // Objects that this method allocates, which may be under construction
    private val targets = targetsOf(insts.toSeq)
    private val storedHere = mutable.HashSet.empty[nir.Global]
    // What a local is a copy of
    private val copies = nir.LocalMap.empty[nir.Val.Local]
    private val nonNullLocals = mutable.HashSet.empty[nir.Local]

    /** None if it stays as it is */
    def result: Option[Seq[nir.Inst]] = {
      split()
      dominators()
      reuseLoads()
      var changed = moveLoads()
      var rounds = 0
      while (changed && rounds < MaxRounds) {
        reuseLoads()
        changed = moveLoads()
        rounds += 1
      }
      val replaced = reuseLoads()
      val moved = nodes.exists(_.moved.nonEmpty)
      if (replaced.isEmpty && !moved) None
      else Some(rewrite(replaced))
    }

    private def split(): Unit = {
      var i = 0
      while (i < insts.length) {
        insts(i) match {
          case label: nir.Inst.Label =>
            nodeOfLabel(label.id) = nodes.length
            label.params.foreach(p => definedIn(p.id) = nodes.length)
            var from = i
            var afterThrowing = false
            var done = false
            i += 1
            while (!done && i < insts.length) {
              insts(i) match {
                case nir.Inst.Let(n, op, unwind) =>
                  val mayThrow = unwind ne nir.Next.None
                  definedIn(n) = nodes.length + (if (mayThrow) 1 else 0)
                  op match {
                    case store: nir.Op.Fieldstore => storedHere += store.name
                    case nir.Op.Copy(v: nir.Val.Local) => copies(n) = v
                    case _                             => ()
                  }
                  if (mayThrow) {
                    nodes += new Node(from, i + 1, afterThrowing, true)
                    from = i + 1
                    afterThrowing = true
                  }
                case _: nir.Inst.Cf =>
                  nodes += new Node(from, i + 1, afterThrowing, false)
                  done = true
                case _ => ()
              }
              i += 1
            }
          case _ => i += 1 // not reachable
        }
      }
      nodes.indices.foreach { from =>
        def edge(next: nir.Next): Unit =
          if (next ne nir.Next.None) {
            val to = nodeOfLabel(next.id)
            nodes(from).succs += to
            nodes(to).preds += from
          }
        insts(nodes(from).end - 1) match {
          case nir.Inst.Let(_, _, unwind) =>
            nodes(from).succs += from + 1
            nodes(from + 1).preds += from
            edge(unwind)
          case nir.Inst.Jump(next)                  => edge(next)
          case nir.Inst.If(_, thenp, elsep)         => edge(thenp); edge(elsep)
          case nir.Inst.LinktimeIf(_, thenp, elsep) =>
            edge(thenp); edge(elsep)
          case nir.Inst.Switch(_, default, cases) =>
            edge(default); cases.foreach(edge(_))
          case nir.Inst.Throw(_, unwind)    => edge(unwind)
          case nir.Inst.Unreachable(unwind) => edge(unwind)
          case _                            => ()
        }
      }
    }

    // Nodes that can be reached, each after one that leads to it
    private val order = mutable.ArrayBuffer.empty[Int]

    private def dominators(): Unit = {
      val position = Array.fill(nodes.length)(-1)
      locally {
        val seen = new Array[Boolean](nodes.length)
        val nextSucc = new Array[Int](nodes.length)
        val stack = mutable.ArrayBuffer(0)
        seen(0) = true
        while (stack.nonEmpty) {
          val node = stack.last
          val succs = nodes(node).succs
          if (nextSucc(node) < succs.length) {
            val succ = succs(nextSucc(node))
            nextSucc(node) += 1
            if (!seen(succ)) {
              seen(succ) = true
              stack += succ
            }
          } else {
            order += node
            stack.remove(stack.length - 1)
          }
        }
        val reversed = order.reverse
        order.clear()
        order ++= reversed
        order.indices.foreach(i => position(order(i)) = i)
      }
      // Cooper, Harvey and Kennedy: A Simple, Fast Dominance Algorithm
      val parent = Array.fill(nodes.length)(-1)
      parent(0) = 0
      var changed = true
      while (changed) {
        changed = false
        order.iterator.drop(1).foreach { node =>
          var common = -1
          nodes(node).preds.foreach { pred =>
            if (position(pred) >= 0 && parent(pred) >= 0) {
              if (common < 0) common = pred
              else {
                var a = common
                var b = pred
                while (a != b) {
                  while (position(a) > position(b)) a = parent(a)
                  while (position(b) > position(a)) b = parent(b)
                }
                common = a
              }
            }
          }
          if (parent(node) != common) {
            parent(node) = common
            changed = true
          }
        }
      }
      order.iterator.drop(1).foreach { node =>
        nodes(node).parent = parent(node)
        nodes(parent(node)).children += node
      }
      var time = 0
      walk { node =>
        time += 1
        nodes(node).enter = time
      } { node =>
        time += 1
        nodes(node).leave = time
      }
    }

    private def isReachable(node: Int): Boolean = nodes(node).enter > 0

    private def dominates(a: Int, b: Int): Boolean =
      nodes(a).enter <= nodes(b).enter && nodes(b).leave <= nodes(a).leave

    /** Down the dominator tree and up again */
    private def walk(enter: Int => Unit)(leave: Int => Unit): Unit = {
      val nextChild = new Array[Int](nodes.length)
      val stack = mutable.ArrayBuffer(0)
      enter(0)
      while (stack.nonEmpty) {
        val node = stack.last
        val children = nodes(node).children
        if (nextChild(node) < children.length) {
          val child = children(nextChild(node))
          nextChild(node) += 1
          stack += child
          enter(child)
        } else {
          stack.remove(stack.length - 1)
          leave(node)
        }
      }
    }

    // What a load that is dropped finds, in the state after the last look
    private val known = mutable.HashMap.empty[nir.Local, nir.Val.Local]

    /** The local that has had the value of `value` for the longest time */
    private def original(value: nir.Val.Local): nir.Val.Local = {
      var current = value
      var done = false
      while (!done) {
        val source =
          if (copies.contains(current.id)) copies(current.id)
          else if (known.contains(current.id)) known(current.id)
          else null
        if (source == null) done = true
        else current = source
      }
      current
    }

    private def keyOf(op: nir.Op): Option[Key] = op match {
      case nir.Op.Fieldload(ty, obj: nir.Val.Local, name)
          if isFrozen(name) && !storedHere(name) =>
        val id = original(obj).id
        if (targets.get(id).contains(Fresh)) None else Some((id, name, ty))
      case _ => None
    }

    /** The loads that find the value of an earlier one, and that */
    private def reuseLoads(): collection.Map[nir.Local, nir.Val.Local] = {
      known.clear()
      val available = mutable.HashMap.empty[Key, nir.Val.Local]
      val added = Array.fill(nodes.length)(List.empty[Key])
      def visit(node: Int, inst: nir.Inst): Unit = inst match {
        case nir.Inst.Let(n, op, _) =>
          keyOf(op).foreach { key =>
            available.get(key) match {
              case Some(value) => known(n) = value
              case None        =>
                available(key) = nir.Val.Local(n, op.resty)
                added(node) ::= key
            }
          }
        case _ => ()
      }
      walk { node =>
        var i = nodes(node).first
        while (i < nodes(node).last) {
          visit(node, insts(i))
          i += 1
        }
        nodes(node).moved.foreach(visit(node, _))
      }(node => added(node).foreach(available -= _))
      known
    }

    private final class Loop(val header: Int) {
      val body = mutable.BitSet(header)
      val latches = mutable.ArrayBuffer.empty[Int]
    }

    private lazy val loops: Seq[Loop] = {
      val found = mutable.LinkedHashMap.empty[Int, Loop]
      order.foreach { latch =>
        nodes(latch).succs.foreach { header =>
          if (dominates(header, latch)) {
            val loop = found.getOrElseUpdate(header, new Loop(header))
            loop.latches += latch
            val todo = mutable.ArrayBuffer(latch)
            while (todo.nonEmpty) {
              val node = todo.remove(todo.length - 1)
              if (isReachable(node) && loop.body.add(node))
                todo ++= nodes(node).preds
            }
          }
        }
      }
      // Those within others first
      found.values.toVector.sortBy(_.body.size)
    }

    /** Moves loads that each iteration of a loop does in front of it */
    private def moveLoads(): Boolean = loops.nonEmpty && {
      var changed = false
      // Where an object is known not to be null, as something is done to it
      val used = mutable.HashMap.empty[nir.Local, List[Int]]
      val loaded = mutable.HashMap.empty[Key, List[Int]]
      def look(node: Int, inst: nir.Inst): Unit = inst match {
        case nir.Inst.Let(n, op, _) =>
          val obj = op match {
            case nir.Op.Fieldload(_, obj, name) =>
              if (isNonNull(name)) nonNullLocals += n
              obj
            case nir.Op.Fieldstore(_, obj, _, _) => obj
            case nir.Op.Method(obj, _)           => obj
            case _                               => nir.Val.Null
          }
          obj match {
            case obj: nir.Val.Local =>
              val id = original(obj).id
              used(id) = node :: used.getOrElse(id, Nil)
            case _ => ()
          }
          if (!known.contains(n)) keyOf(op).foreach { key =>
            loaded(key) = node :: loaded.getOrElse(key, Nil)
          }
        case _ => ()
      }
      order.foreach { node =>
        var i = nodes(node).first
        while (i < nodes(node).last) {
          look(node, insts(i))
          i += 1
        }
        nodes(node).moved.foreach(look(node, _))
      }

      def isObjectAt(value: nir.Val.Local, node: Int): Boolean =
        nonNullLocals(value.id) || (value.ty match {
          case ty: nir.Type.RefKind => !ty.isNullable
          case _                    => false
        }) || used.getOrElse(value.id, Nil).exists(dominates(_, node))

      loops.foreach { loop =>
        nodes(loop.header).preds
          .filter(p => isReachable(p) && !loop.body(p)) match {
          case mutable.ArrayBuffer(before)
              if insts(nodes(before).end - 1).isInstanceOf[nir.Inst.Jump] =>
            // Whether nothing has happened yet in the loop that an exception
            // thrown in front of it would hide
            var starts = false
            def visit(inst: nir.Inst): Unit = inst match {
              case let @ nir.Inst.Let(n, op: nir.Op.Fieldload, unwind)
                  if !known.contains(n) =>
                val throwsFirst = starts && (unwind eq nir.Next.None)
                keyOf(op).foreach { key =>
                  val obj = original(op.obj.asInstanceOf[nir.Val.Local])
                  if (definedIn.contains(obj.id) &&
                      !loop.body(definedIn(obj.id)) &&
                      (throwsFirst || isObjectAt(obj, before)) &&
                      !loaded(key).exists(dominates(_, before))) {
                    val id = freshLocal()
                    nodes(before).moved +=
                      nir.Inst.Let(id, op.copy(obj = obj), nir.Next.None)(
                        let.pos,
                        let.scopeId
                      )
                    definedIn(id) = before
                    if (isNonNull(op.name)) nonNullLocals += id
                    loaded(key) = before :: loaded(key)
                    used(obj.id) = before :: used.getOrElse(obj.id, Nil)
                    changed = true
                  }
                }
              case _ => ()
            }
            loop.body.foreach { node =>
              if (loop.latches.forall(dominates(node, _))) {
                starts = node == loop.header
                var i = nodes(node).first
                while (i < nodes(node).last) {
                  visit(insts(i))
                  starts &&= isHarmless(insts(i))
                  i += 1
                }
                starts = false
                nodes(node).moved.toList.foreach(visit(_))
              }
            }
          case _ => ()
        }
      }
      changed
    }

    /** Has no effect but a NullPointerException, if that */
    private def isHarmless(inst: nir.Inst): Boolean = inst match {
      case _: nir.Inst.Label      => true
      case nir.Inst.Let(_, op, _) =>
        op match {
          case nir.Op.Bin(bin, _, _, _) =>
            bin match {
              case nir.Bin.Sdiv | nir.Bin.Udiv | nir.Bin.Srem | nir.Bin.Urem =>
                false
              case _ => true
            }
          case _: nir.Op.Comp | _: nir.Op.Conv | _: nir.Op.Copy |
              _: nir.Op.Fieldload | _: nir.Op.Arraylength =>
            true
          case _ => false
        }
      case _ => false
    }

    private lazy val freshLocal = nir.Fresh(insts.toSeq)

    private def rewrite(
        replaced: collection.Map[nir.Local, nir.Val.Local]
    ): Seq[nir.Inst] = {
      val out = mutable.ArrayBuffer.empty[nir.Inst]
      val movedTo = mutable.LongMap.empty[Int]
      nodes.indices.foreach { node =>
        if (nodes(node).moved.nonEmpty) movedTo(nodes(node).end - 1) = node
      }
      var dropsEdge = false
      def add(inst: nir.Inst): Unit = inst match {
        case let @ nir.Inst.Let(n, _, unwind) if replaced.contains(n) =>
          if (unwind ne nir.Next.None) dropsEdge = true
          out += nir.Inst.Let(
            n,
            nir.Op.Copy(original(replaced(n))),
            nir.Next.None
          )(
            let.pos,
            let.scopeId
          )
        case _ => out += inst
      }
      insts.indices.foreach { i =>
        movedTo.get(i).foreach(nodes(_).moved.foreach(add(_)))
        add(insts(i))
      }
      if (dropsEdge) nir.ControlFlow.removeDeadBlocks(out.toSeq)
      else out.toSeq
    }
  }

  /** Loads that depend on others that move */
  private final val MaxRounds = 3
}

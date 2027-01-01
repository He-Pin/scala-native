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

/** Conservative intra-procedural escape analysis for `Op.Lambda` stack
 *  allocation under one-shot continuations (`delimcc_oneshot`).
 *
 *  Commit `5a90567ee` added a blanket `heapAlloc(n)` fallback in `Lower.scala`
 *  whenever `meta.usesOneShotContinuations && !meta.usesMultiShotContinuations`
 *  because one-shot continuations may suspend and migrate between carrier OS
 *  threads.
 *
 *  When explicitly opted in via `GC_HELIX_ONESHOT_STACK_LAMBDA=1`, this helper
 *  re-enables `stackAlloc` for a lambda ONLY when:
 *    1. Opt-in env flag `GC_HELIX_ONESHOT_STACK_LAMBDA=1` is active (default
 *       `false` / safe).
 *    2. In `Lower.scala`, `HelixPushStackRoots` is skipped when
 *       `meta.usesOneShotContinuations && !meta.usesMultiShotContinuations`, so
 *       lambdas with reference-typed (`RefKind`), raw pointer (`Ptr`), or
 *       aggregate-nested heap-ref/ptr captures are conservatively kept on the
 *       heap under Helix barriers.
 *    3. Intra-procedural analysis proves no alias of the lambda pointer escapes
 *       the current frame:
 *         - never returned (`Inst.Ret`) or thrown (`Inst.Throw`),
 *         - never stored as a value into a field, array, var, or raw memory,
 *         - never laundered through a non-`Bitcast` `Op.Conv` (e.g. `Ptrtoint`),
 *         - never passed to any call, EXCEPT a direct `nir.Val.Local` in
 *           receiver position (`args.head`) of a direct call to `op.impl` when
 *           `calleeProvenNonSuspending` is explicitly `true` (defaults to
 *           `false`, strictly fail-closed until an inter-procedural proof
 *           establishes BOTH non-suspension AND `this`-non-escape inside
 *           `op.impl`),
 *         - never passed to an unwind handler edge or `Next.Case`.
 */
private[scalanative] object HelixLambdaEscape {

  def isOptInEnabled(env: String => Option[String] = sys.env.get): Boolean =
    HelixStatepointGate.isTruthy(env("GC_HELIX_ONESHOT_STACK_LAMBDA"))

  private def containsHeapRefOrPtr(ty: nir.Type): Boolean = ty match {
    case _: nir.Type.RefKind          => true
    case nir.Type.Ptr                 => true
    case nir.Type.StructValue(tys)    => tys.exists(containsHeapRefOrPtr)
    case nir.Type.ArrayValue(elem, _) => containsHeapRefOrPtr(elem)
    case _                            => false
  }

  /** Returns `true` iff `op` at `local` in `defn` may safely use `stackAlloc`
   *  when only `delimcc_oneshot` is linked.
   */
  def canStackAllocOneShot(
      meta: Metadata,
      defn: nir.Defn.Define,
      local: nir.Local,
      op: nir.Op.Lambda
  ): Boolean =
    canStackAllocOneShot(
      meta.platform.useHelixGCBarriers,
      defn,
      local,
      op,
      sys.env.get,
      calleeProvenNonSuspending = false
    )

  /** Pure overload for direct unit testing and explicit proof wiring. */
  def canStackAllocOneShot(
      useHelixGCBarriers: Boolean,
      defn: nir.Defn.Define,
      local: nir.Local,
      op: nir.Op.Lambda,
      env: String => Option[String] = sys.env.get,
      calleeProvenNonSuspending: Boolean = false
  ): Boolean = {
    if (!isOptInEnabled(env)) return false
    // Lower.scala skips HelixPushStackRoots when usesOneShotContinuations &&
    // !usesMultiShotContinuations. Reject RefKind, Ptr, and aggregate-nested
    // ref/ptr captures under Helix barriers so captured pointers cannot become
    // invisible to GC roots.
    if (useHelixGCBarriers &&
        op.desc.captureTypes.exists(containsHeapRefOrPtr)) {
      return false
    }
    !escapesIntraProcedural(defn, local, op, calleeProvenNonSuspending)
  }

  private def containsAlias(v: nir.Val, aliases: mutable.Set[Long]): Boolean =
    v match {
      case nir.Val.Local(id, _)      => aliases.contains(id.id)
      case nir.Val.StructValue(vals) => vals.exists(containsAlias(_, aliases))
      case nir.Val.ArrayValue(_, vs) => vs.exists(containsAlias(_, aliases))
      case nir.Val.Const(inner)      => containsAlias(inner, aliases)
      case _                         => false
    }

  private def opContainsAlias(op: nir.Op, aliases: mutable.Set[Long]): Boolean = {
    var found = false
    val checker = new nir.Traverse {
      override def onVal(value: nir.Val): Unit = {
        if (!found && containsAlias(value, aliases)) found = true
        else if (!found) super.onVal(value)
      }
    }
    checker.onOp(op)
    found
  }

  private def checkNextNoEscape(
      next: nir.Next,
      aliases: mutable.Set[Long],
      insideUnwind: Boolean = false
  ): Boolean = next match {
    case nir.Next.Unwind(_, handler) =>
      checkNextNoEscape(handler, aliases, insideUnwind = true)
    case nir.Next.Case(value, target) =>
      !containsAlias(value, aliases) &&
        checkNextNoEscape(target, aliases, insideUnwind)
    case nir.Next.Label(_, args) =>
      if (insideUnwind) !args.exists(containsAlias(_, aliases))
      else true
    case _ => true
  }

  /** Pure conservative intra-procedural escape analysis.
   *
   *  **Precondition**: This check runs inside `Lower.scala`'s `slot != null`
   *  branch, which already enforces `LambdaEscapeAnalysis` invariants (no `this`
   *  escape and no loop-carried `isPhiRoot` across iterations).
   *
   *  **Fail-closed call rule (`calleeProvenNonSuspending`)**: Because an
   *  ordinarily named lambda body (`applyImpl`, `run`, etc.) can transitively
   *  suspend on a one-shot continuation or escape `this`, direct calls to
   *  `op.impl` with a direct `nir.Val.Local` alias in receiver position are
   *  rejected unless `calleeProvenNonSuspending` is explicitly `true` (default
   *  `false`). Any caller passing `true` must prove BOTH non-suspension AND
   *  `this`-non-escape inside `op.impl`.
   *
   *  Returns `true` if any alias of `local` may escape `defn`'s frame, or
   *  `false` if it is proven frame-local.
   */
  def escapesIntraProcedural(
      defn: nir.Defn.Define,
      local: nir.Local,
      op: nir.Op.Lambda,
      calleeProvenNonSuspending: Boolean = false
  ): Boolean = {
    val insts = defn.insts
    val labelParams = mutable.LongMap.empty[Seq[nir.Val.Local]]
    val labelIt = insts.iterator
    while (labelIt.hasNext) {
      labelIt.next() match {
        case nir.Inst.Label(id, params) => labelParams(id.id) = params
        case _                          => ()
      }
    }

    // Step 1: fixed-point collection of all intra-procedural aliases of `local`
    // (Copy, Bitcast, As, Elem derived pointers, and block-param phi flows).
    val aliases = mutable.Set[Long](local.id)
    var changed = true

    def propagateNext(next: nir.Next): Unit = next match {
      case nir.Next.Label(target, args) =>
        val params = labelParams.getOrNull(target.id)
        if (params != null) {
          val ps = params.iterator
          val as = args.iterator
          while (ps.hasNext && as.hasNext) {
            val p = ps.next()
            val a = as.next()
            if (containsAlias(a, aliases) && aliases.add(p.id.id)) {
              changed = true
            }
          }
        }
      case nir.Next.Unwind(_, next) => propagateNext(next)
      case nir.Next.Case(_, next)   => propagateNext(next)
      case _                        => ()
    }

    while (changed) {
      changed = false
      val it = insts.iterator
      while (it.hasNext) {
        it.next() match {
          case nir.Inst.Let(id, letOp, unwind) =>
            propagateNext(unwind)
            val createsAlias = letOp match {
              case nir.Op.Copy(v)                      => containsAlias(v, aliases)
              case nir.Op.As(_, v)                     => containsAlias(v, aliases)
              case nir.Op.Conv(nir.Conv.Bitcast, _, v) => containsAlias(v, aliases)
              case nir.Op.Elem(_, ptr, _)              => containsAlias(ptr, aliases)
              case _                                   => false
            }
            if (createsAlias && aliases.add(id.id)) {
              changed = true
            }
          case nir.Inst.Jump(next) =>
            propagateNext(next)
          case nir.Inst.If(_, thenp, elsep) =>
            propagateNext(thenp)
            propagateNext(elsep)
          case nir.Inst.Switch(_, default, cases) =>
            propagateNext(default)
            cases.foreach(propagateNext)
          case nir.Inst.Throw(_, unwind) =>
            propagateNext(unwind)
          case nir.Inst.Unreachable(unwind) =>
            propagateNext(unwind)
          case _ => ()
        }
      }
    }

    // Step 2: verify every use of every alias is strictly non-escaping.
    val checkIt = insts.iterator
    while (checkIt.hasNext) {
      checkIt.next() match {
        case nir.Inst.Let(_, letOp, unwind) =>
          if (!checkNextNoEscape(unwind, aliases)) return true
          letOp match {
            case _: nir.Op.Copy                      => ()
            case _: nir.Op.As                        => ()
            case nir.Op.Conv(nir.Conv.Bitcast, _, _) => ()
            case _: nir.Op.Elem                      => ()
            case nir.Op.Conv(_, _, v) =>
              if (containsAlias(v, aliases)) return true
            case nir.Op.Fieldload(_, _, _) => ()
            case nir.Op.Fieldstore(_, _, _, v) =>
              if (containsAlias(v, aliases)) return true
            case nir.Op.Arrayload(_, _, _) => ()
            case nir.Op.Arraystore(_, _, _, v) =>
              if (containsAlias(v, aliases)) return true
            case nir.Op.Load(_, _, _, _, _) => ()
            case nir.Op.Store(_, _, v, _, _, _) =>
              if (containsAlias(v, aliases)) return true
            case nir.Op.Varload(_) => ()
            case nir.Op.Varstore(_, v) =>
              if (containsAlias(v, aliases)) return true
            case nir.Op.Comp(_, _, _, _) => ()
            case nir.Op.Is(_, _)         => ()
            case nir.Op.Call(_, callee, args) =>
              if (containsAlias(callee, aliases)) return true
              val isDirectSelfInvoke =
                calleeProvenNonSuspending && callee == op.impl &&
                  args.headOption.exists(_.isInstanceOf[nir.Val.Local]) &&
                  !args.tail.exists(containsAlias(_, aliases))
              if (!isDirectSelfInvoke && args.exists(containsAlias(_, aliases))) {
                return true
              }
            case nir.Op.Method(obj, _) =>
              // Virtual method lookup without proven non-escaping immediate
              // invoke is treated conservatively as escaping.
              if (containsAlias(obj, aliases)) return true
            case nir.Op.Lambda(_, _, captures) =>
              if (captures.exists(containsAlias(_, aliases))) return true
            case nir.Op.Box(_, v) =>
              if (containsAlias(v, aliases)) return true
            case nir.Op.Unbox(_, v) =>
              if (containsAlias(v, aliases)) return true
            case nir.Op.Insert(aggr, v, _) =>
              if (containsAlias(aggr, aliases) || containsAlias(v, aliases)) return true
            case nir.Op.Extract(_, _) => ()
            case nir.Op.Fence(_)      => ()
            case other =>
              // Fail closed if any other opcode carries an alias operand.
              if (opContainsAlias(other, aliases)) return true
          }
        case nir.Inst.Ret(v) =>
          if (containsAlias(v, aliases)) return true
        case nir.Inst.Throw(v, unwind) =>
          if (containsAlias(v, aliases) || !checkNextNoEscape(unwind, aliases)) {
            return true
          }
        case nir.Inst.Unreachable(unwind) =>
          if (!checkNextNoEscape(unwind, aliases)) return true
        case nir.Inst.If(cond, thenp, elsep) =>
          if (containsAlias(cond, aliases) ||
              !checkNextNoEscape(thenp, aliases) ||
              !checkNextNoEscape(elsep, aliases)) {
            return true
          }
        case nir.Inst.Switch(scrut, default, cases) =>
          if (containsAlias(scrut, aliases) ||
              !checkNextNoEscape(default, aliases) ||
              cases.exists(!checkNextNoEscape(_, aliases))) {
            return true
          }
        case nir.Inst.Jump(next) =>
          if (!checkNextNoEscape(next, aliases)) return true
        case _: nir.Inst.Label => ()
        case _                 => ()
      }
    }

    false
  }
}

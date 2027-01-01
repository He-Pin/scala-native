package scala.scalanative
package codegen

import scala.annotation.tailrec
import scala.collection.mutable

import scalanative.nir.ControlFlow.Graph

/** Finds the conversions of a reference to a raw pointer whose result leaves
 *  the method for a place the collector does not see.
 *
 *  An address stored to memory is dealt with at the store, a reference that is
 *  itself an argument of a foreign function at the call. The address of an
 *  object can also be an argument of a foreign function, which may keep it (the
 *  context of a callback registered with a C library), or leave the method in a
 *  `Ptr` or as an integer and reach a foreign function elsewhere. The copy the
 *  library keeps is not updated when the object moves, so the object has to
 *  stay where it is.
 *
 *  Addresses of the elements and fields of an object are left out: they are
 *  passed to foreign functions all the time (`array.at(0)`), the callee uses
 *  them during the call only, and the frame of the caller keeps the object in
 *  place for that long. A function that keeps such an address needs an object
 *  that was pinned by the program.
 */
private[codegen] object HelixObjectAddresses {
  import HelixBarriers._

  /** Foreign functions that do not keep the pointers they are given, besides
   *  the runtime's own, whose names start with `scalanative_`
   */
  private val nonRetaining =
    Set("memcpy", "memmove", "memset", "memcmp", "memchr", "strlen")

  def isNonRetaining(function: String): Boolean =
    function.startsWith("scalanative_") || function.startsWith("llvm.") ||
      nonRetaining.contains(function)

  /** The class library, its runtime and the bindings of the C atomics use
   *  object addresses only during a call, or pin the object themselves. The
   *  optimizer can inline user code into their methods, so an address that is
   *  put in a `Ptr`, a lambda or an object of another class, or passed to a
   *  method that is not known to be one of theirs, leaves there too.
   */
  private val libraries = Seq(
    "java.",
    "scala.runtime.",
    "scala.scalanative.runtime.",
    "scala.scalanative.libc."
  )

  private def isLibrary(owner: nir.Global): Boolean = {
    val id = owner.top.id
    libraries.exists(id.startsWith(_))
  }

  /** Whether `x & mask` is at most the tag of an address, not an address */
  private def isTagMask(mask: nir.Val): Boolean = mask match {
    case nir.Val.Int(bits)  => bits >= 0 && bits <= 0xffff
    case nir.Val.Long(bits) => bits >= 0L && bits <= 0xffffL
    case nir.Val.Size(bits) => bits >= 0L && bits <= 0xffffL
    case _                  => false
  }

  private def boxesPointer(method: nir.Global.Member): Boolean =
    method.sig.unmangled match {
      case nir.Sig.Method("fromRawPtr" | "boxToPtr", _, _) => true
      case _ => method.owner == nir.Rt.BoxedPtr.name && method.sig.isCtor
    }

  /** The conversions, by the local they define */
  def escaping(
      defn: nir.Global.Member,
      cfg: Graph,
      is32Bit: Boolean,
      isMovable: nir.Type => Boolean
  ): collection.Set[nir.Local] = {
    val sources = mutable.Set.empty[nir.Local]
    // The stack slots that a local can point into
    val pointsInto = mutable.Map.empty[nir.Local, Set[nir.Local]]
    foreachOp(cfg) {
      case (id, nir.Op.Conv(nir.Conv.Bitcast, nir.Type.Ptr, obj))
          if isHelixReferenceType(obj.ty) && !isHelixConstantNonHeap(obj) &&
            isMovable(obj.ty) =>
        sources += id
      case (id, nir.Op.Stackalloc(_, _)) => pointsInto(id) = Set(id)
      case _                             => ()
    }
    if (sources.isEmpty) return sources

    val blocks = cfg.all.toSeq
    var changed = false

    def slotsOf(address: nir.Val): Set[nir.Local] = address match {
      case nir.Val.Local(id, _) => pointsInto.getOrElse(id, Set.empty)
      case _                    => Set.empty
    }
    def flowsTo(id: nir.Local, address: nir.Val): Unit = {
      val before = pointsInto.getOrElse(id, Set.empty[nir.Local])
      val after = before ++ slotsOf(address)
      if (after.size > before.size) {
        pointsInto(id) = after
        changed = true
      }
    }
    changed = pointsInto.nonEmpty
    while (changed) {
      changed = false
      blocks.foreach {
        _.insts.foreach { inst =>
          inst match {
            case nir.Inst.Let(id, op, _) =>
              op match {
                case nir.Op.Copy(value)       => flowsTo(id, value)
                case nir.Op.Conv(_, _, value) => flowsTo(id, value)
                case nir.Op.Elem(_, value, _) => flowsTo(id, value)
                case nir.Op.Varload(slot)     => flowsTo(id, slot)
                case nir.Op.Varstore(nir.Val.Local(slot, _), value) =>
                  flowsTo(slot, value)
                case _ => ()
              }
            case _ => ()
          }
          foreachPassed(cfg, inst)(flowsTo)
        }
      }
    }

    @tailrec def carriesAddress(ty: nir.Type): Boolean = ty match {
      case nir.Type.Ptr | nir.Type.Long | nir.Type.Size => true
      case nir.Type.Int                                 => is32Bit
      case nir.Type.Var(ty)                             => carriesAddress(ty)
      case _                                            => false
    }

    // Values that leave the method, and slots whose contents leave it
    val escaped = mutable.Set.empty[nir.Local]
    val exposed = mutable.Set.empty[nir.Local]
    def escape(value: nir.Val): Unit = value match {
      case nir.Val.Local(id, ty) if carriesAddress(ty) =>
        if (escaped.add(id)) changed = true
      case _ => ()
    }
    def expose(address: nir.Val): Unit =
      slotsOf(address).foreach { slot =>
        if (exposed.add(slot)) changed = true
      }
    def leave(value: nir.Val): Unit = {
      escape(value)
      expose(value)
    }

    val cmpXchgAddr = mutable.LongMap.empty[nir.Val]
    val inLibrary = isLibrary(defn)
    foreachOp(cfg) {
      case (id, nir.Op.CmpXchg(_, address, _, desired, _, _, _)) =>
        cmpXchgAddr(id.id) = address
        if (!inLibrary && slotsOf(address).isEmpty) leave(desired)
      case (_, nir.Op.AtomicStore(_, address, value, _)) =>
        if (!inLibrary && slotsOf(address).isEmpty) leave(value)
      case (_, nir.Op.AtomicUpdate(_, _, address, value, _)) =>
        if (!inLibrary && slotsOf(address).isEmpty) leave(value)
      case (_, nir.Op.Call(_, callee, args)) =>
        callee match {
          case nir.Val.Global(g: nir.Global.Member, _) =>
            externName(g) match {
              case Some(function) =>
                if (!isNonRetaining(function)) args.foreach(leave)
                // An integer is stored, an address is where to store it
                else if (function.startsWith("scalanative_atomic_"))
                  args.foreach(arg => if (arg.ty != nir.Type.Ptr) escape(arg))
              case None =>
                if (!inLibrary || !isLibrary(g)) args.foreach(leave)
                else if (boxesPointer(g)) args.foreach(escape)
            }
          case _ => args.foreach(leave)
        }
      case (_, nir.Op.Box(_, value)) =>
        if (!inLibrary) leave(value)
        else if (carriesAddress(value.ty)) leave(value)
      case (_, nir.Op.Fieldstore(_, _, field, value)) =>
        if (!inLibrary || !isLibrary(field)) leave(value)
      case (_, nir.Op.Arraystore(_, _, _, value)) if !inLibrary =>
        leave(value)
      case (_, nir.Op.Arrayalloc(_, nir.Val.ArrayValue(_, values), _))
          if !inLibrary =>
        values.foreach(leave)
      case (_, nir.Op.Lambda(_, _, captures)) =>
        captures.foreach(leave)
      case _ => ()
    }
    if (!inLibrary) blocks.foreach {
      _.insts.foreach {
        case nir.Inst.Ret(value) => leave(value)
        case _                   => ()
      }
    }

    val backwards = blocks.reverse
    changed = true
    while (changed) {
      changed = false
      backwards.foreach {
        _.insts.reverseIterator.foreach { inst =>
          foreachPassed(cfg, inst) { (param, arg) =>
            if (escaped.contains(param)) escape(arg)
          }
          inst match {
            case nir.Inst.Let(id, op, _) =>
              op match {
                case nir.Op.Varstore(nir.Val.Local(slot, _), value)
                    if escaped.contains(slot) =>
                  escape(value)
                case nir.Op.Store(_, address, value, _, _, _)
                    if slotsOf(address).exists(exposed.contains) =>
                  leave(value)
                case nir.Op.AtomicStore(_, address, value, _)
                    if slotsOf(address).exists(exposed.contains) =>
                  leave(value)
                case nir.Op.AtomicUpdate(_, _, address, value, _)
                    if slotsOf(address).exists(exposed.contains) =>
                  leave(value)
                case nir.Op.CmpXchg(_, address, _, desired, _, _, _)
                    if slotsOf(address).exists(exposed.contains) =>
                  leave(desired)
                case _ if !escaped.contains(id)               => ()
                case nir.Op.Copy(value)                       => escape(value)
                case nir.Op.Conv(_, _, value)                 => escape(value)
                case nir.Op.Varload(slot)                     => escape(slot)
                case nir.Op.Load(_, address, _, _, _)         => expose(address)
                case nir.Op.AtomicLoad(_, address, _)         => expose(address)
                case nir.Op.AtomicUpdate(_, _, address, _, _) =>
                  expose(address)
                case nir.Op.Extract(nir.Val.Local(aggrId, _), Seq(0)) =>
                  cmpXchgAddr.get(aggrId.id).foreach(expose)
                // Tags are added to an address and taken off again
                case nir.Op.Bin(nir.Bin.And, _, left, right) =>
                  if (!isTagMask(right)) escape(left)
                  if (!isTagMask(left)) escape(right)
                case nir.Op.Bin(
                      nir.Bin.Iadd | nir.Bin.Or | nir.Bin.Xor,
                      _,
                      left,
                      right
                    ) =>
                  escape(left)
                  escape(right)
                case nir.Op.Bin(
                      nir.Bin.Isub | nir.Bin.Shl | nir.Bin.Lshr | nir.Bin.Ashr,
                      _,
                      left,
                      _
                    ) =>
                  escape(left)
                case _ => ()
              }
            case _ => ()
          }
        }
      }
    }
    sources.filter(escaped.contains)
  }

  /** The parameters of blocks that `inst` jumps to, with their arguments */
  private def foreachPassed(cfg: Graph, inst: nir.Inst)(
      f: (nir.Local, nir.Val) => Unit
  ): Unit = {
    def passed(next: nir.Next): Unit = next match {
      case nir.Next.Label(target, args) =>
        cfg.blockOption(target).foreach { block =>
          block.params.iterator.zip(args.iterator).foreach {
            case (param, arg) => f(param.id, arg)
          }
        }
      case nir.Next.Case(_, next)   => passed(next)
      case nir.Next.Unwind(_, next) => passed(next)
      case _                        => ()
    }
    inst match {
      case nir.Inst.Let(_, _, unwind)   => passed(unwind)
      case nir.Inst.Jump(next)          => passed(next)
      case nir.Inst.If(_, thenp, elsep) =>
        passed(thenp)
        passed(elsep)
      case nir.Inst.Switch(_, default, cases) =>
        passed(default)
        cases.foreach(passed)
      case nir.Inst.Throw(_, unwind)    => passed(unwind)
      case nir.Inst.Unreachable(unwind) => passed(unwind)
      case _                            => ()
    }
  }

  private def foreachOp(cfg: Graph)(f: ((nir.Local, nir.Op)) => Unit): Unit =
    cfg.all.foreach {
      _.insts.foreach {
        case nir.Inst.Let(id, op, _) => f((id, op))
        case _                       => ()
      }
    }
}

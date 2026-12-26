package scala.scalanative
package codegen
package llvm

/** The functions of `stdatomic.c` that take one LLVM instruction.
 *
 *  They are C functions, so without link-time optimization every atomic access
 *  of an object file is a call. The code generator writes the instruction in
 *  place where the types and the memory orders are known, see
 *  `AbstractCodeGen.genAtomicFunction`.
 */
private[codegen] object AtomicFunctions {

  sealed trait Operation
  case object Load extends Operation
  case object Store extends Operation
  final case class CompareExchange(weak: Boolean) extends Operation
  final case class ReadModifyWrite(op: ir.AtomicRMWOp) extends Operation

  /** @param explicitOrders
   *    whether the last arguments are memory orders, otherwise the operation is
   *    sequentially consistent
   */
  final case class Function(
      operation: Operation,
      valueType: String,
      explicitOrders: Boolean
  )

  final val ThreadFence = "scalanative_atomic_thread_fence"

  /** The values of `memory_order` in C and C++. */
  object MemoryOrder {
    final val Relaxed = 0
    final val Consume = 1
    final val Acquire = 2
    final val Release = 3
    final val AcqRel = 4
    final val SeqCst = 5
  }

  private final val Prefix = "scalanative_atomic_"

  /** The value of a function that returns a constant of `memory_order`. */
  private val memoryOrders: Map[String, Int] = Map(
    "relaxed" -> MemoryOrder.Relaxed,
    "consume" -> MemoryOrder.Consume,
    "acquire" -> MemoryOrder.Acquire,
    "release" -> MemoryOrder.Release,
    "acq_rel" -> MemoryOrder.AcqRel,
    "seq_cst" -> MemoryOrder.SeqCst
  ).map { case (name, order) => (s"${Prefix}memory_order_$name", order) }

  /** Not `bool`: its representation in memory and in registers differ. */
  private val valueTypes = Seq(
    "byte",
    "ubyte",
    "short",
    "ushort",
    "int",
    "uint",
    "long",
    "ulong",
    "llong",
    "ullong",
    "intptr"
  )

  private val functions: Map[String, Function] = {
    val operations = Seq[(String, Operation)](
      "load" -> Load,
      "store" -> Store,
      "exchange" -> ReadModifyWrite(ir.AtomicRMWOp.Xchg),
      "compare_exchange_strong" -> CompareExchange(weak = false),
      "compare_exchange_weak" -> CompareExchange(weak = true),
      "fetch_add" -> ReadModifyWrite(ir.AtomicRMWOp.Add),
      "fetch_sub" -> ReadModifyWrite(ir.AtomicRMWOp.Sub),
      "fetch_and" -> ReadModifyWrite(ir.AtomicRMWOp.And),
      "fetch_or" -> ReadModifyWrite(ir.AtomicRMWOp.Or),
      "fetch_xor" -> ReadModifyWrite(ir.AtomicRMWOp.Xor)
    )
    (for {
      (name, operation) <- operations
      valueType <- valueTypes
      explicitOrders <- Seq(false, true)
    } yield {
      val explicitName = if (explicitOrders) "_explicit" else ""
      s"$Prefix$name${explicitName}_$valueType" ->
        Function(operation, valueType, explicitOrders)
    }).toMap
  }

  /** Whether the member is a function of `stdatomic.c` known here. */
  def isAtomicFunction(member: nir.Global.Member): Boolean =
    member.sig.isExtern && (member.sig.unmangled match {
      case nir.Sig.Extern(id) =>
        id.startsWith(Prefix) && {
          id == ThreadFence || functions.contains(id) ||
          memoryOrders.contains(id)
        }
      case _ => false
    })

  def memoryOrder(name: String): Option[Int] =
    if (name.startsWith(Prefix)) memoryOrders.get(name) else None

  def get(name: String): Option[Function] =
    if (name.startsWith(Prefix)) functions.get(name) else None

  /** The size of the C type, 0 if it does not match the type in NIR. */
  def sizeOf(
      valueType: String,
      ty: nir.Type,
      sizeOfPtr: Int,
      targetsWindows: Boolean
  ): Int = {
    val cSize = valueType match {
      case "byte" | "ubyte"   => 1
      case "short" | "ushort" => 2
      case "int" | "uint"     => 4
      case "long" | "ulong"   => if (targetsWindows) 4 else sizeOfPtr
      case "llong" | "ullong" => 8
      case "intptr"           => sizeOfPtr
      case _                  => 0
    }
    val nirSize = ty match {
      case nir.Type.Byte                => 1
      case nir.Type.Short               => 2
      case nir.Type.Int                 => 4
      case nir.Type.Long                => 8
      case nir.Type.Size | nir.Type.Ptr => sizeOfPtr
      case _                            => 0
    }
    if (cSize == nirSize) cSize else 0
  }
}

package scala.scalanative
package nir
package serialization

import java.net.URI
import java.nio.ByteBuffer
import java.nio.charset.StandardCharsets

import scala.annotation.{switch, tailrec}
import scala.collection.{immutable, mutable}
import scala.reflect.ClassTag
import scala.util.control.NonFatal

import scala.scalanative.nir.serialization.{Tags => T}
import scala.scalanative.util.ScalaStdlibCompat.ArraySeqCompat
import scala.scalanative.util.TypeOps.TypeNarrowing

class DeserializationException(
    global: nir.Global,
    file: String,
    compatVersion: Int,
    revision: Int,
    cause: Throwable
) extends RuntimeException(
      s"Failed to deserialize definition of ${global} defined in $file. NIR version:${compatVersion}.${revision}.",
      cause
    )

// scalafmt: { maxColumn = 120}
final class BinaryDeserializer(buffer: ByteBuffer, nirSource: NIRSource) {
  import buffer._

  lazy val prelude = Prelude.readFrom(buffer, nirSource.debugName)

  final def deserialize(): Seq[Defn] = {
    val allDefns = mutable.UnrolledBuffer.empty[Defn]
    offsets.foreach {
      case (global, offset) =>
        buffer.position(prelude.sections.defns + offset)
        try allDefns += getDefn()
        catch {
          case NonFatal(ex) =>
            throw new DeserializationException(
              global,
              nirSource.debugName,
              compatVersion = prelude.compat,
              revision = prelude.revision,
              cause = ex
            )
        }
    }
    allDefns.toSeq
  }

  // Ordered: field layout follows declaration order
  private lazy val offsets: mutable.ArrayBuffer[(Global, Int)] = {
    buffer.position(prelude.sections.offsets)
    val entries = mutable.ArrayBuffer.empty[(Global, Int)]

    while ({
      val global = getGlobal()
      val offset = getLebSignedInt()
      global match {
        case Global.None => false
        case _           =>
          entries += global -> offset
          true
      }
    }) ()

    entries
  }

  private val cache = new mutable.LongMap[Any]
  private def in[T](start: Int)(getT: => T): T = {
    val target = start + getLebUnsignedInt()
    cache
      .getOrElseUpdate(
        target, {
          val pos = buffer.position()
          buffer.position(target)
          try getT
          finally buffer.position(pos)
        }
      )
      .asInstanceOf[T]
  }

  private def getTag(): Byte = get()

  // Leb128 decoders
  private def getLebChar(): Char = getLebUnsignedInt().toChar
  private def getLebShort(): Short = getLebSignedInt().toShort
  private def getLebSignedInt(): Int = {
    var result, shift, count = 0
    var byte: Byte = -1
    while ({
      byte = buffer.get()
      result |= (byte & 0x7f).toInt << shift
      shift += 7
      count += 1
      (byte & 0x80) != 0 && count < 5
    }) ()
    if ((byte & 0x80) == 0x80) throw new Exception("Invalid LEB128 sequence")

    // Sign extend
    if (shift < 32 && (byte & 0x40) != 0) {
      result |= (-1 << shift)
    }
    result
  }

  private def getLebSignedLong(): Long = {
    var result = 0L
    var shift, count = 0
    var byte: Byte = -1
    while ({
      byte = buffer.get()
      result |= (byte & 0x7f).toLong << shift
      shift += 7
      count += 1
      (byte & 0x80) != 0 && count < 10
    }) ()

    if ((byte & 0x80) == 0x80) throw new Exception("Invalid LEB128 sequence")
    // Sign extend
    if (shift < 64 && (byte & 0x40) != 0) {
      result |= (-1L << shift)
    }
    result
  }

  def getLebUnsignedInt(): Int = {
    var result, shift, count = 0
    var byte: Byte = -1
    while ({
      byte = buffer.get()
      result |= (byte & 0x7f) << shift
      shift += 7
      count += 1
      (byte & 0x80) != 0 && count < 5
    }) ()
    if ((byte & 0x80) == 0x80) throw new Exception("Invalid LEB128 sequence")
    result
  }

  def getLebUnsignedLong(): Long = {
    var result = 0L
    var shift, count = 0
    var byte: Byte = -1
    while ({
      byte = buffer.get()
      result |= (byte & 0x7f).toLong << shift
      shift += 7
      count += 1
      (byte & 0x80) != 0 && count < 10
    }) ()
    if ((byte & 0x80) == 0x80) throw new Exception("Invalid LEB128 sequence")
    result
  }

  private def getSeq[T: ClassTag](getT: => T): Seq[T] =
    ArraySeqCompat.fill(getLebUnsignedInt())(getT)
  private def getOpt[T](getT: => T): Option[T] =
    if (get == 0) None
    else Some(getT)

  private def getString(): String = in(prelude.sections.strings) {
    val length = getLebUnsignedInt()
    val chars = new Array[Char](length)
    var i = 0
    while (i < length) {
      chars(i) = getLebChar()
      i += 1
    }
    new String(chars)
  }

  private def getBytes(): Array[Byte] = {
    val arr = new Array[Byte](getLebUnsignedInt())
    get(arr)
    arr
  }

  private def getBool(): Boolean = get != 0

  private def getAttrs(): Attrs = Attrs.fromSeq(getSeq(getAttr()))
  private def getAttr(): Attr = (getTag(): @switch) match {
    case T.MayInlineAttr    => Attr.MayInline
    case T.InlineHintAttr   => Attr.InlineHint
    case T.NoInlineAttr     => Attr.NoInline
    case T.AlwaysInlineAttr => Attr.AlwaysInline

    case T.MaySpecialize => Attr.MaySpecialize
    case T.NoSpecialize  => Attr.NoSpecialize

    case T.UnOptAttr   => Attr.UnOpt
    case T.NoOptAttr   => Attr.NoOpt
    case T.DidOptAttr  => Attr.DidOpt
    case T.BailOptAttr => Attr.BailOpt(getString())

    case T.DynAttr         => Attr.Dyn
    case T.StubAttr        => Attr.Stub
    case T.ExternAttr      => Attr.Extern(getBool())
    case T.LinkAttr        => Attr.Link(getString())
    case T.DefineAttr      => Attr.Define(getString())
    case T.AbstractAttr    => Attr.Abstract
    case T.VolatileAttr    => Attr.Volatile
    case T.FinalAttr       => Attr.Final
    case T.SealedAttr      => Attr.Sealed
    case T.SafePublishAttr => Attr.SafePublish

    case T.LinkCppRuntimeAttr   => Attr.LinkCppRuntime
    case T.LinktimeResolvedAttr => Attr.LinktimeResolved
    case T.UsesIntrinsicAttr    => Attr.UsesIntrinsic
    case T.AlignAttr            => Attr.Alignment(getLebSignedInt(), getOpt(getString()))
    case T.TargetFeaturesAttr   => Attr.TargetFeatures(getSeq(getString()))
  }

  private def getBin(): Bin = (getTag(): @switch) match {
    case T.IaddBin => Bin.Iadd
    case T.FaddBin => Bin.Fadd
    case T.IsubBin => Bin.Isub
    case T.FsubBin => Bin.Fsub
    case T.ImulBin => Bin.Imul
    case T.FmulBin => Bin.Fmul
    case T.SdivBin => Bin.Sdiv
    case T.UdivBin => Bin.Udiv
    case T.FdivBin => Bin.Fdiv
    case T.SremBin => Bin.Srem
    case T.UremBin => Bin.Urem
    case T.FremBin => Bin.Frem
    case T.ShlBin  => Bin.Shl
    case T.LshrBin => Bin.Lshr
    case T.AshrBin => Bin.Ashr
    case T.AndBin  => Bin.And
    case T.OrBin   => Bin.Or
    case T.XorBin  => Bin.Xor
  }

  private def getScopeId() = new ScopeId(getLebUnsignedInt())
  private def getInsts(): Seq[Inst] = in(prelude.sections.insts) {
    val raw = getSeq(getInst())
    if (prelude.revision < Versions.arrayTypesRevision)
      BinaryDeserializer.recoverPreRev12ArrayClassOf(raw)
    else raw
  }
  private def getInst(): Inst = {
    val tag = getTag()
    implicit val pos: nir.SourcePosition = getPosition()
    implicit def scope: nir.ScopeId = getScopeId()
    (tag: @switch) match {
      case T.LabelInst       => Inst.Label(getLocal(), getParams())
      case T.LetInst         => Inst.Let(getLocal(), getOp(), Next.None)
      case T.LetUnwindInst   => Inst.Let(getLocal(), getOp(), getNext())
      case T.RetInst         => Inst.Ret(getVal())
      case T.JumpInst        => Inst.Jump(getNext())
      case T.IfInst          => Inst.If(getVal(), getNext(), getNext())
      case T.SwitchInst      => Inst.Switch(getVal(), getNext(), getNexts())
      case T.ThrowInst       => Inst.Throw(getVal(), getNext())
      case T.UnreachableInst => Inst.Unreachable(getNext())
      case T.LinktimeIfInst  =>
        Inst.LinktimeIf(getLinktimeCondition(), getNext(), getNext())
    }
  }

  private def getComp(): Comp = (getTag(): @switch) match {
    case T.IeqComp => Comp.Ieq
    case T.IneComp => Comp.Ine
    case T.UgtComp => Comp.Ugt
    case T.UgeComp => Comp.Uge
    case T.UltComp => Comp.Ult
    case T.UleComp => Comp.Ule
    case T.SgtComp => Comp.Sgt
    case T.SgeComp => Comp.Sge
    case T.SltComp => Comp.Slt
    case T.SleComp => Comp.Sle

    case T.FeqComp => Comp.Feq
    case T.FneComp => Comp.Fne
    case T.FgtComp => Comp.Fgt
    case T.FgeComp => Comp.Fge
    case T.FltComp => Comp.Flt
    case T.FleComp => Comp.Fle
  }

  private def getConv(): Conv = (getTag(): @switch) match {
    case T.TruncConv     => Conv.Trunc
    case T.ZextConv      => Conv.Zext
    case T.SextConv      => Conv.Sext
    case T.FptruncConv   => Conv.Fptrunc
    case T.FpextConv     => Conv.Fpext
    case T.FptouiConv    => Conv.Fptoui
    case T.FptosiConv    => Conv.Fptosi
    case T.UitofpConv    => Conv.Uitofp
    case T.SitofpConv    => Conv.Sitofp
    case T.PtrtointConv  => Conv.Ptrtoint
    case T.InttoptrConv  => Conv.Inttoptr
    case T.BitcastConv   => Conv.Bitcast
    case T.SSizeCastConv => Conv.SSizeCast
    case T.ZSizeCastConv => Conv.ZSizeCast
  }

  import Defn.Define.DebugInfo

  private def getLexicalScope() = DebugInfo.LexicalScope(
    id = getScopeId(),
    parent = getScopeId(),
    srcPosition = getPosition()
  )

  private def getDebugInfo(): Defn.Define.DebugInfo =
    Defn.Define.DebugInfo(
      localNames = getLocalNames(),
      lexicalScopes = getSeq(getLexicalScope())
    )

  private def getDefn(): Defn = {
    val tag = getTag()
    val name = getGlobal()
    val attrs = getAttrs()
    implicit val position: nir.SourcePosition = getPosition()
    (tag: @switch) match {
      case T.VarDefn     => Defn.Var(attrs, name.narrow[nir.Global.Member], getType(), getVal())
      case T.ConstDefn   => Defn.Const(attrs, name.narrow[nir.Global.Member], getType(), getVal())
      case T.DeclareDefn =>
        Defn.Declare(attrs, name.narrow[nir.Global.Member], getType().narrow[Type.Function])
      case T.DefineDefn =>
        Defn.Define(attrs, name.narrow[nir.Global.Member], getType().narrow[Type.Function], getInsts(), getDebugInfo())
      case T.TraitDefn => Defn.Trait(attrs, name.narrow[nir.Global.Top], getGlobals().narrow[Seq[nir.Global.Top]])
      case T.ClassDefn =>
        Defn.Class(
          attrs,
          name.narrow[nir.Global.Top],
          getGlobalOpt().narrow[Option[nir.Global.Top]],
          getGlobals().narrow[Seq[nir.Global.Top]]
        )
      case T.ModuleDefn =>
        Defn.Module(
          attrs,
          name.narrow[nir.Global.Top],
          getGlobalOpt().narrow[Option[nir.Global.Top]],
          getGlobals().narrow[Seq[nir.Global.Top]]
        )
    }
  }

  private def getGlobals(): Seq[Global] = getSeq(getGlobal())
  private def getGlobalOpt(): Option[Global] = getOpt(getGlobal())
  private def getGlobal(): Global = in(prelude.sections.globals) {
    (getTag(): @switch) match {
      case T.NoneGlobal   => nir.Global.None
      case T.TopGlobal    => nir.Global.Top(getString())
      case T.MemberGlobal => nir.Global.Member(getGlobal().narrow[nir.Global.Top], getSig())
    }
  }

  private def getSig(): Sig = new Sig(getString())

  private def getLocal(): Local = Local(getLebUnsignedLong())

  private def getNexts(): Seq[Next] = getSeq(getNext())
  private def getNext(): Next = (getTag(): @switch) match {
    case T.NoneNext   => Next.None
    case T.UnwindNext => Next.Unwind(getParam(), getNext())
    case T.CaseNext   => Next.Case(getVal(), getNext())
    case T.LabelNext  => Next.Label(getLocal(), getVals())
  }

  private def getOp(): Op = {
    (getTag(): @switch) match {
      case T.CallOp         => Op.Call(getType().narrow[Type.Function], getVal(), getVals())
      case T.LoadOp         => Op.Load(getType(), getVal(), None)
      case T.LoadAtomicOp   => Op.Load(getType(), getVal(), Some(getMemoryOrder()))
      case T.StoreOp        => Op.Store(getType(), getVal(), getVal(), None)
      case T.StoreAtomicOp  => Op.Store(getType(), getVal(), getVal(), Some(getMemoryOrder()))
      case T.ElemOp         => Op.Elem(getType(), getVal(), getVals())
      case T.ExtractOp      => Op.Extract(getVal(), getSeq(getLebSignedInt()))
      case T.InsertOp       => Op.Insert(getVal(), getVal(), getSeq(getLebSignedInt()))
      case T.StackallocOp   => Op.Stackalloc(getType(), getVal())
      case T.BinOp          => Op.Bin(getBin(), getType(), getVal(), getVal())
      case T.CompOp         => Op.Comp(getComp(), getType(), getVal(), getVal())
      case T.ConvOp         => Op.Conv(getConv(), getType(), getVal())
      case T.FenceOp        => Op.Fence(getMemoryOrder())
      case T.AtomicLoadOp   => Op.AtomicLoad(getType(), getVal(), getVal())
      case T.AtomicStoreOp  => Op.AtomicStore(getType(), getVal(), getVal(), getVal())
      case T.AtomicUpdateOp =>
        Op.AtomicUpdate(AtomicUpdate.byTag(getLebUnsignedInt()), getType(), getVal(), getVal(), getVal())
      case T.CmpXchgOp     => Op.CmpXchg(getType(), getVal(), getVal(), getVal(), getBool(), getVal(), getVal())
      case T.AtomicFenceOp => Op.AtomicFence(getVal(), getBool())

      case T.LoadAlignedOp =>
        Op.Load(getType(), getVal(), getOpt(getMemoryOrder()), alignment = Some(getLebUnsignedInt()))
      case T.StoreAlignedOp =>
        Op.Store(getType(), getVal(), getVal(), getOpt(getMemoryOrder()), alignment = Some(getLebUnsignedInt()))
      case T.VectorExtractOp => Op.VectorExtract(getVal(), getVal())
      case T.VectorInsertOp  => Op.VectorInsert(getVal(), getVal(), getVal())
      case T.VectorShuffleOp => Op.VectorShuffle(getVal(), getVal(), getSeq(getLebUnsignedInt()))

      case T.ClassallocOp     => Op.Classalloc(getGlobal().narrow[nir.Global.Top], None)
      case T.ClassallocZoneOp => Op.Classalloc(getGlobal().narrow[nir.Global.Top], Some(getVal()))
      case T.FieldloadOp      => Op.Fieldload(getType(), getVal(), getGlobal().narrow[nir.Global.Member])
      case T.FieldstoreOp     => Op.Fieldstore(getType(), getVal(), getGlobal().narrow[nir.Global.Member], getVal())
      case T.FieldOp          => Op.Field(getVal(), getGlobal().narrow[nir.Global.Member])
      case T.MethodOp         => Op.Method(getVal(), getSig())
      case T.DynmethodOp      => Op.Dynmethod(getVal(), getSig())
      case T.ModuleOp         => Op.Module(getGlobal().narrow[nir.Global.Top])
      case T.AsOp             => Op.As(getType(), getVal())
      case T.IsOp             => Op.Is(getType(), getVal())
      case T.CopyOp           => Op.Copy(getVal())
      case T.BoxOp            => Op.Box(getType(), getVal())
      case T.UnboxOp          => Op.Unbox(getType(), getVal())
      case T.VarOp            => Op.Var(getType())
      case T.VarloadOp        => Op.Varload(getVal())
      case T.VarstoreOp       => Op.Varstore(getVal(), getVal())
      case T.ArrayallocOp     => Op.Arrayalloc(getType(), getVal(), None)
      case T.ArrayallocZoneOp => Op.Arrayalloc(getType(), getVal(), Some(getVal()))
      case T.ArrayloadOp      => Op.Arrayload(getType(), getVal(), getVal())
      case T.ArraystoreOp     => Op.Arraystore(getType(), getVal(), getVal(), getVal())
      case T.ArraylengthOp    => Op.Arraylength(getVal())
      case T.SizeOfOp         => Op.SizeOf(getType())
      case T.AlignmentOfOp    => Op.AlignmentOf(getType())
      case T.LambdaOp         =>
        val desc = LambdaDescriptor(
          traits = getGlobals().map(_.narrow[nir.Global.Top]),
          sam = getSig(),
          captureTypes = getTypes(),
          bridges = getSeq(getSig()),
          reflectiveSig = getOpt(getSig())
        )
        Op.Lambda(desc, getVal().asInstanceOf[Val.Global], getVals())
    }
  }

  private def getParams(): Seq[Val.Local] = getSeq(getParam())
  private def getParam(): Val.Local = Val.Local(getLocal(), getType())

  private def getTypes(): Seq[Type] = getSeq(getType())
  private def getType(): Type = in(prelude.sections.types) {
    (getTag(): @switch) match {
      case T.VarargType      => Type.Vararg
      case T.PtrType         => Type.Ptr
      case T.BoolType        => Type.Bool
      case T.CharType        => Type.Char
      case T.ByteType        => Type.Byte
      case T.ShortType       => Type.Short
      case T.IntType         => Type.Int
      case T.LongType        => Type.Long
      case T.FloatType       => Type.Float
      case T.DoubleType      => Type.Double
      case T.ArrayValueType  => Type.ArrayValue(getType(), getLebUnsignedInt())
      case T.StructValueType => Type.StructValue(getTypes())
      case T.FunctionType    => Type.Function(getTypes(), getType())

      case T.NullType    => Type.Null
      case T.NothingType => Type.Nothing
      case T.VirtualType => Type.Virtual
      case T.VarType     => Type.Var(getType())
      case T.UnitType    => Type.Unit
      case T.ArrayType   => Type.Array(getType(), getBool())
      case T.RefType     => Type.Ref(getGlobal().narrow[nir.Global.Top], getBool(), getBool())
      case T.SizeType    => Type.Size
      case T.Int128Type  => Type.Int128
      case T.VectorType  => Type.Vector(getType(), getLebUnsignedInt())
    }
  }

  private def getVals(): Seq[Val] = getSeq(getVal())
  private def getVal(): Val = in(prelude.sections.vals) {
    (getTag(): @switch) match {
      case T.TrueVal        => Val.True
      case T.FalseVal       => Val.False
      case T.NullVal        => Val.Null
      case T.ZeroVal        => Val.Zero(getType())
      case T.ByteVal        => Val.Byte(get())
      case T.CharVal        => Val.Char(getLebChar())
      case T.ShortVal       => Val.Short(getLebShort())
      case T.IntVal         => Val.Int(getLebSignedInt())
      case T.LongVal        => Val.Long(getLebSignedLong())
      case T.FloatVal       => Val.Float(getFloat)
      case T.DoubleVal      => Val.Double(getDouble)
      case T.StructValueVal => Val.StructValue(getVals())
      case T.ArrayValueVal  => Val.ArrayValue(getType(), getVals())
      case T.ByteStringVal  => Val.ByteString(getBytes())
      case T.LocalVal       => Val.Local(getLocal(), getType())
      case T.GlobalVal      => Val.Global(getGlobal(), getType())

      case T.UnitVal    => Val.Unit
      case T.ConstVal   => Val.Const(getVal())
      case T.StringVal  => Val.String(getString())
      case T.VirtualVal => Val.Virtual(getLebUnsignedLong())
      case T.ClassOfVal =>
        if (prelude.revision >= Versions.arrayTypesRevision) Val.ClassOf(getType())
        else Val.ClassOf(getGlobal().narrow[Global.Top])
      case T.SizeVal        => Val.Size(getLebUnsignedLong())
      case T.Int128Val      => Val.Int128(getLebSignedLong(), getLebUnsignedLong())
      case T.VectorValueVal => Val.VectorValue(getType(), getVals())
    }
  }

  private def getMemoryOrder(): MemoryOrder = (getTag(): @switch) match {
    case T.Unordered      => MemoryOrder.Unordered
    case T.MonotonicOrder => MemoryOrder.Monotonic
    case T.AcquireOrder   => MemoryOrder.Acquire
    case T.ReleaseOrder   => MemoryOrder.Release
    case T.AcqRelOrder    => MemoryOrder.AcqRel
    case T.SeqCstOrder    => MemoryOrder.SeqCst
  }

  private def getLinktimeCondition(): LinktimeCondition =
    (getTag(): @switch) match {
      case LinktimeCondition.Tag.SimpleCondition =>
        LinktimeCondition.SimpleCondition(
          propertyName = getString(),
          comparison = getComp(),
          value = getVal()
        )(getPosition())

      case LinktimeCondition.Tag.ComplexCondition =>
        LinktimeCondition.ComplexCondition(
          op = getBin(),
          left = getLinktimeCondition(),
          right = getLinktimeCondition()
        )(getPosition())

      case n => util.unsupported(s"Unknown linktime condition tag: ${n}")
    }

  def getPosition(): nir.SourcePosition = in(prelude.sections.positions) {
    val file = getString() match {
      case ""   => nir.SourceFile.Virtual
      case path => nir.SourceFile.Relative(path)
    }
    val line = getLebUnsignedInt()
    val column = getLebUnsignedInt()
    nir.SourcePosition(source = file, line = line, column = column, nirSource = nirSource)
  }

  def getLocalNames(): LocalNames = {
    val size = getLebUnsignedInt()
    if (size == 0) Map.empty
    else {
      val b = Map.newBuilder[Local, String]
      b.sizeHint(size)
      for (_ <- 0 until size) {
        b += getLocal() -> getString()
      }
      b.result()
    }
  }

}

private[serialization] object BinaryDeserializer {
  private val ArraysClass = Global.Top("java.util.Arrays")
  private val ArraysModule = Global.Top("java.util.Arrays$")
  private val ReflectArrayClass = Global.Top("java.lang.reflect.Array")
  private val ReflectArrayModule = Global.Top("java.lang.reflect.Array$")
  private val ObjectArrayVal = Val.ClassOf(Rt.ObjectArray.name)
  private val RefArray = Type.Array(Rt.Object)

  private val CopyOfStaticSig =
    Sig.Method("copyOf", Seq(RefArray, Type.Int, Rt.Class, RefArray), Sig.Scope.PublicStatic).mangled
  private val CopyOfModuleSig =
    Sig.Method("copyOf", Seq(RefArray, Type.Int, Rt.Class, RefArray), Sig.Scope.Public).mangled
  private val CopyOfRangeStaticSig =
    Sig.Method("copyOfRange", Seq(RefArray, Type.Int, Type.Int, Rt.Class, RefArray), Sig.Scope.PublicStatic).mangled
  private val CopyOfRangeModuleSig =
    Sig.Method("copyOfRange", Seq(RefArray, Type.Int, Type.Int, Rt.Class, RefArray), Sig.Scope.Public).mangled
  private val NewInstanceStaticSig =
    Sig.Method("newInstance", Seq(Rt.Class, Type.Int, Rt.Object), Sig.Scope.PublicStatic).mangled
  private val NewInstanceModuleSig =
    Sig.Method("newInstance", Seq(Rt.Class, Type.Int, Rt.Object), Sig.Scope.Public).mangled

  /** Recover erased `classOf[Array[T]]` arguments in NIR older than `Versions.arrayTypesRevision` (pre-0.5.15).
   *
   *  Before NIR revision 12, `nscplugin` compiled every `classOf[Array[T]]` (for reference `T`) to
   *  `Val.ClassOf(Rt.ObjectArray)`. Under strict array casts, calls such as
   *  `Arrays.copyOf(arr, len, classOf[Array[T]])` in published `native0.5` libraries (e.g.
   *  `cats.effect.unsafe.TimerHeap`) allocate an `Object[]` and immediately fail the subsequent `Op.As` to `Array[T]`.
   *  When an erased `Val.ClassOf(Rt.ObjectArray)` is passed to a known typed-array allocation method and the call
   *  result is unconditionally cast (`Op.As`) in the same basic block (with no `Op.Is` guard and no conflicting casts
   *  elsewhere in the method), restore the exact `Val.ClassOf`.
   */
  private[serialization] def recoverPreRev12ArrayClassOf(insts: Seq[Inst]): Seq[Inst] = {
    if (!mayContainErasedArrayClassOfCall(insts)) return insts

    val copyOfClassOf = mutable.Set.empty[Local]
    val copyRoot = mutable.HashMap.empty[Local, Local]
    val methodTarget = mutable.HashMap.empty[Local, Global.Member]
    val guardedRoots = mutable.Set.empty[Local]
    val defBlockAndPos = mutable.HashMap.empty[Local, (Int, Int)]
    val allCastTargets = mutable.HashMap.empty[Local, Option[Type.Array]]
    val sameBlockCasts = mutable.HashMap.empty[Local, Option[Type.Array]]

    def resolveCopyRoot(local: Local): Local = {
      var cur = local
      var steps = 0
      val limit = copyRoot.size
      while (copyRoot.contains(cur) && steps < limit) {
        cur = copyRoot(cur)
        steps += 1
      }
      cur
    }

    var curBlock = 0
    var idx = 0
    insts.foreach {
      case Inst.Label(_, _) =>
        curBlock += 1
        idx += 1
      case Inst.Let(id, op, next) =>
        if (next != Next.None) {
          curBlock += 1
        }
        defBlockAndPos(id) = (curBlock, idx)
        op match {
          case Op.Copy(v) =>
            v match {
              case `ObjectArrayVal`  => copyOfClassOf += id
              case Val.Local(src, _) => copyRoot(id) = src
              case _                 => ()
            }
          case Op.Method(obj, sig) =>
            obj.ty match {
              case Type.Ref(owner, _, _) =>
                methodTarget(id) = Global.Member(owner, sig)
              case _ => ()
            }
          case _ => ()
        }
        idx += 1
      case _: Inst.Cf =>
        curBlock += 1
        idx += 1
    }

    def recordTarget(
        map: mutable.HashMap[Local, Option[Type.Array]],
        root: Local,
        normalized: Type.Array
    ): Unit =
      map.get(root) match {
        case None =>
          map(root) = Some(normalized)
        case Some(Some(prev)) if prev == normalized =>
          ()
        case Some(_) =>
          map(root) = None
      }

    curBlock = 0
    idx = 0
    insts.foreach {
      case Inst.Label(_, _) =>
        curBlock += 1
        idx += 1
      case Inst.Let(_, op, next) =>
        op match {
          case Op.Is(_, Val.Local(src, _)) =>
            guardedRoots += resolveCopyRoot(src)
          case Op.As(targetTy @ Type.Array(elem, _), Val.Local(src, _)) if Type.hasSyntheticArrayClass(elem) =>
            val normalized = targetTy.copy(nullable = true)
            val root = resolveCopyRoot(src)
            recordTarget(allCastTargets, root, normalized)
            defBlockAndPos.get(root) match {
              case Some((defBlk, defIdx)) if defBlk == curBlock && idx > defIdx =>
                recordTarget(sameBlockCasts, root, normalized)
              case _ => ()
            }
          case _ => ()
        }
        if (next != Next.None) {
          curBlock += 1
        }
        idx += 1
      case _: Inst.Cf =>
        curBlock += 1
        idx += 1
    }

    if (sameBlockCasts.isEmpty) return insts

    def isErasedObjectArrayClassOf(v: Val): Boolean = v match {
      case `ObjectArrayVal` => true
      case Val.Local(id, _) => copyOfClassOf.contains(resolveCopyRoot(id))
      case _                => false
    }

    def resolveCallee(ptr: Val): Option[Global.Member] = ptr match {
      case Val.Global(m: Global.Member, _) => Some(m)
      case Val.Local(id, _)                => methodTarget.get(id)
      case _                               => None
    }

    var changed = false
    val updated = insts.map {
      case inst @ Inst.Let(id, call @ Op.Call(_, ptr, args), _) =>
        val recovered: Option[(Int, Type)] =
          if (guardedRoots.contains(id)) None
          else
            (sameBlockCasts.get(id).flatten, allCastTargets.get(id).flatten) match {
              case (Some(targetTy), Some(allTy)) if targetTy == allTy =>
                resolveCallee(ptr).flatMap {
                  case Global.Member(owner, sig)
                      if (owner == ArraysClass && sig == CopyOfStaticSig && args.length == 3) ||
                        (owner == ArraysModule && sig == CopyOfModuleSig && args.length == 4) ||
                        (owner == ArraysClass && sig == CopyOfRangeStaticSig && args.length == 4) ||
                        (owner == ArraysModule && sig == CopyOfRangeModuleSig && args.length == 5) =>
                    val clsIdx = args.length - 1
                    if (targetTy != RefArray && isErasedObjectArrayClassOf(args(clsIdx)))
                      Some((clsIdx, targetTy))
                    else None
                  case Global.Member(owner, sig)
                      if (owner == ReflectArrayClass && sig == NewInstanceStaticSig && args.length == 2) ||
                        (owner == ReflectArrayModule && sig == NewInstanceModuleSig && args.length == 3) =>
                    val clsIdx = args.length - 2
                    targetTy.ty match {
                      case innerTy @ Type.Array(innerElem, _)
                          if Type.hasSyntheticArrayClass(innerElem) &&
                            innerTy != RefArray &&
                            isErasedObjectArrayClassOf(args(clsIdx)) =>
                        Some((clsIdx, innerTy))
                      case _ => None
                    }
                  case _ => None
                }
              case _ => None
            }
        recovered match {
          case Some((clsIdx, recoveredTy)) =>
            changed = true
            val newArgs = args.updated(clsIdx, Val.ClassOf(recoveredTy))
            inst.copy(op = call.copy(args = newArgs))(inst.pos, inst.scopeId)
          case None => inst
        }
      case inst => inst
    }
    if (changed) updated else insts
  }

  private def mayContainErasedArrayClassOfCall(insts: Seq[Inst]): Boolean = {
    var hasClassOf = false
    var hasCall = false
    val it = insts.iterator
    while (it.hasNext && !(hasClassOf && hasCall)) {
      it.next() match {
        case Inst.Let(_, Op.Copy(`ObjectArrayVal`), _) =>
          hasClassOf = true
        case Inst.Let(_, Op.Call(_, _, args), _) =>
          hasCall = true
          if (!hasClassOf && args.contains(ObjectArrayVal)) hasClassOf = true
        case _ => ()
      }
    }
    hasClassOf && hasCall
  }
}

package scala.scalanative
package nir
package serialization

import java.io.ByteArrayOutputStream
import java.nio.ByteBuffer
import java.nio.channels.Channels

import org.junit.Assert._
import org.junit.Test

class BinaryDeserializerSuite {
  private implicit val pos: SourcePosition = SourcePosition.NoPosition
  private implicit val scopeId: ScopeId = ScopeId.TopLevel

  private val ArraysClass = Global.Top("java.util.Arrays")
  private val ArraysModule = Global.Top("java.util.Arrays$")
  private val ReflectArrayClass = Global.Top("java.lang.reflect.Array")
  private val NodeType = Type.Ref(Global.Top("example.TimerHeap$Node"))
  private val NodeArray = Type.Array(NodeType)
  private val OtherArray = Type.Array(Type.Ref(Global.Top("example.Other")))
  private val RefArray = Type.Array(Rt.Object)
  private val ObjectArrayClassOf = Val.ClassOf(Rt.ObjectArray.name)

  private val CopyOfStatic = Global.Member(
    ArraysClass,
    Sig
      .Method(
        "copyOf",
        Seq(RefArray, Type.Int, Rt.Class, RefArray),
        Sig.Scope.PublicStatic
      )
      .mangled
  )
  private val CopyOfStaticTy =
    Type.Function(Seq(RefArray, Type.Int, Rt.Class), RefArray)

  private val CopyOfModule = Global.Member(
    ArraysModule,
    Sig
      .Method(
        "copyOf",
        Seq(RefArray, Type.Int, Rt.Class, RefArray),
        Sig.Scope.Public
      )
      .mangled
  )
  private val CopyOfModuleTy =
    Type.Function(
      Seq(Type.Ref(ArraysModule), RefArray, Type.Int, Rt.Class),
      RefArray
    )

  private val CopyOfRangeStatic = Global.Member(
    ArraysClass,
    Sig
      .Method(
        "copyOfRange",
        Seq(RefArray, Type.Int, Type.Int, Rt.Class, RefArray),
        Sig.Scope.PublicStatic
      )
      .mangled
  )
  private val CopyOfRangeStaticTy =
    Type.Function(Seq(RefArray, Type.Int, Type.Int, Rt.Class), RefArray)

  private val NewInstanceStatic = Global.Member(
    ReflectArrayClass,
    Sig
      .Method(
        "newInstance",
        Seq(Rt.Class, Type.Int, Rt.Object),
        Sig.Scope.PublicStatic
      )
      .mangled
  )
  private val NewInstanceStaticTy =
    Type.Function(Seq(Rt.Class, Type.Int), Rt.Object)

  /** Serialize definitions and patch the NIR prelude revision (and for
   *  revisions < `Versions.arrayTypesRevision`, the `ClassOfVal` payload in
   *  practice was written as a `Global.Top` offset rather than a `Type` offset;
   *  `recoverPreRev12ArrayClassOf` handles the deserialized instructions).
   */
  private def roundTripCurrentRevision(defn: Defn.Define): Defn.Define = {
    val baos = new ByteArrayOutputStream()
    val serializer = new BinarySerializer(Channels.newChannel(baos))
    serializer.serialize(Seq(defn))
    val buf = ByteBuffer.wrap(baos.toByteArray)
    val deserializer = new BinaryDeserializer(buf, NIRSource.None)
    deserializer.deserialize().head.asInstanceOf[Defn.Define]
  }

  private def extractCallClassArg(insts: Seq[Inst], local: Local): Val =
    insts
      .collectFirst {
        case Inst.Let(`local`, Op.Call(_, _, args), _) => args.last
      }
      .getOrElse(fail(s"Missing call for $local").asInstanceOf[Val])

  @Test def recoverPreRev12ArraysCopyOfStatic(): Unit = {
    val lArr = Local(1)
    val lCall = Local(2)
    val lCast = Local(3)
    val insts = Seq(
      Inst.Label(Local(0), Seq(Val.Local(lArr, NodeArray))),
      Inst.Let(
        lCall,
        Op.Call(
          CopyOfStaticTy,
          Val.Global(CopyOfStatic, Type.Ptr),
          Seq(Val.Local(lArr, NodeArray), Val.Int(8), ObjectArrayClassOf)
        ),
        Next.None
      ),
      Inst.Let(lCast, Op.As(NodeArray, Val.Local(lCall, RefArray)), Next.None),
      Inst.Ret(Val.Local(lCast, NodeArray))
    )

    val recovered = BinaryDeserializer.recoverPreRev12ArrayClassOf(insts)
    assertEquals(Val.ClassOf(NodeArray), extractCallClassArg(recovered, lCall))
  }

  @Test def recoverPreRev12ArraysCopyOfWithUnwindHandler(): Unit = {
    val lArr = Local(1)
    val lCall = Local(2)
    val lCast = Local(3)
    val lHandler = Local(4)
    val unwind = Next.Unwind(Val.Local(Local(5), Rt.Object), Next(lHandler))
    val insts = Seq(
      Inst.Label(Local(0), Seq(Val.Local(lArr, NodeArray))),
      Inst.Let(
        lCall,
        Op.Call(
          CopyOfStaticTy,
          Val.Global(CopyOfStatic, Type.Ptr),
          Seq(Val.Local(lArr, NodeArray), Val.Int(8), ObjectArrayClassOf)
        ),
        unwind
      ),
      Inst.Let(lCast, Op.As(NodeArray, Val.Local(lCall, RefArray)), unwind),
      Inst.Ret(Val.Local(lCast, NodeArray))
    )

    val recovered = BinaryDeserializer.recoverPreRev12ArrayClassOf(insts)
    assertEquals(Val.ClassOf(NodeArray), extractCallClassArg(recovered, lCall))
  }

  @Test def recoverPreRev12ArraysCopyOfModuleWithCopiedClassOf(): Unit = {
    val lArr = Local(1)
    val lMod = Local(2)
    val lMeth = Local(3)
    val lCls = Local(4)
    val lCall = Local(5)
    val lAlias = Local(6)
    val lCast = Local(7)
    val insts = Seq(
      Inst.Label(Local(0), Seq(Val.Local(lArr, NodeArray))),
      Inst.Let(lMod, Op.Module(ArraysModule), Next.None),
      Inst.Let(
        lMeth,
        Op.Method(Val.Local(lMod, Type.Ref(ArraysModule)), CopyOfModule.sig),
        Next.None
      ),
      Inst.Let(lCls, Op.Copy(ObjectArrayClassOf), Next.None),
      Inst.Let(
        lCall,
        Op.Call(
          CopyOfModuleTy,
          Val.Local(lMeth, Type.Ptr),
          Seq(
            Val.Local(lMod, Type.Ref(ArraysModule)),
            Val.Local(lArr, NodeArray),
            Val.Int(16),
            Val.Local(lCls, Rt.Class)
          )
        ),
        Next.None
      ),
      Inst.Let(lAlias, Op.Copy(Val.Local(lCall, RefArray)), Next.None),
      Inst.Let(lCast, Op.As(NodeArray, Val.Local(lAlias, RefArray)), Next.None),
      Inst.Ret(Val.Local(lCast, NodeArray))
    )

    val recovered = BinaryDeserializer.recoverPreRev12ArrayClassOf(insts)
    assertEquals(Val.ClassOf(NodeArray), extractCallClassArg(recovered, lCall))
  }

  @Test def recoverPreRev12ArraysCopyOfRange(): Unit = {
    val lArr = Local(1)
    val lCall = Local(2)
    val lCast = Local(3)
    val insts = Seq(
      Inst.Label(Local(0), Seq(Val.Local(lArr, NodeArray))),
      Inst.Let(
        lCall,
        Op.Call(
          CopyOfRangeStaticTy,
          Val.Global(CopyOfRangeStatic, Type.Ptr),
          Seq(
            Val.Local(lArr, NodeArray),
            Val.Int(0),
            Val.Int(4),
            ObjectArrayClassOf
          )
        ),
        Next.None
      ),
      Inst.Let(lCast, Op.As(NodeArray, Val.Local(lCall, RefArray)), Next.None),
      Inst.Ret(Val.Local(lCast, NodeArray))
    )

    val recovered = BinaryDeserializer.recoverPreRev12ArrayClassOf(insts)
    assertEquals(Val.ClassOf(NodeArray), extractCallClassArg(recovered, lCall))
  }

  @Test def recoverPreRev12ReflectArrayNewInstanceNested(): Unit = {
    val nestedNodeArray = Type.Array(NodeArray)
    val lCall = Local(1)
    val lCast = Local(2)
    val insts = Seq(
      Inst.Label(Local(0), Seq.empty),
      Inst.Let(
        lCall,
        Op.Call(
          NewInstanceStaticTy,
          Val.Global(NewInstanceStatic, Type.Ptr),
          Seq(ObjectArrayClassOf, Val.Int(4))
        ),
        Next.None
      ),
      Inst.Let(
        lCast,
        Op.As(nestedNodeArray, Val.Local(lCall, Rt.Object)),
        Next.None
      ),
      Inst.Ret(Val.Local(lCast, nestedNodeArray))
    )

    val recovered = BinaryDeserializer.recoverPreRev12ArrayClassOf(insts)
    val clsArg = recovered
      .collectFirst {
        case Inst.Let(`lCall`, Op.Call(_, _, args), _) => args.head
      }
      .getOrElse(fail("Missing newInstance call").asInstanceOf[Val])
    assertEquals(Val.ClassOf(NodeArray), clsArg)
  }

  @Test def preserveGenuineObjectArrayWithoutNarrowCast(): Unit = {
    val lArr = Local(1)
    val lCall = Local(2)
    val insts = Seq(
      Inst.Label(Local(0), Seq(Val.Local(lArr, NodeArray))),
      Inst.Let(
        lCall,
        Op.Call(
          CopyOfStaticTy,
          Val.Global(CopyOfStatic, Type.Ptr),
          Seq(Val.Local(lArr, NodeArray), Val.Int(8), ObjectArrayClassOf)
        ),
        Next.None
      ),
      Inst.Ret(Val.Local(lCall, RefArray))
    )

    val recovered = BinaryDeserializer.recoverPreRev12ArrayClassOf(insts)
    assertEquals(ObjectArrayClassOf, extractCallClassArg(recovered, lCall))
  }

  @Test def preserveAmbiguousMultipleCasts(): Unit = {
    val lArr = Local(1)
    val lCall = Local(2)
    val lCast1 = Local(3)
    val lCast2 = Local(4)
    val insts = Seq(
      Inst.Label(Local(0), Seq(Val.Local(lArr, NodeArray))),
      Inst.Let(
        lCall,
        Op.Call(
          CopyOfStaticTy,
          Val.Global(CopyOfStatic, Type.Ptr),
          Seq(Val.Local(lArr, NodeArray), Val.Int(8), ObjectArrayClassOf)
        ),
        Next.None
      ),
      Inst.Let(lCast1, Op.As(NodeArray, Val.Local(lCall, RefArray)), Next.None),
      Inst
        .Let(lCast2, Op.As(OtherArray, Val.Local(lCall, RefArray)), Next.None),
      Inst.Ret(Val.Local(lCast1, NodeArray))
    )

    val recovered = BinaryDeserializer.recoverPreRev12ArrayClassOf(insts)
    assertEquals(ObjectArrayClassOf, extractCallClassArg(recovered, lCall))
  }

  @Test def preserveGuardedIsInstanceAndCrossBlockCast(): Unit = {
    val lArr = Local(1)
    val lCall = Local(2)
    val lIs = Local(3)
    val lThen = Local(4)
    val lElse = Local(5)
    val lCast = Local(6)
    val insts = Seq(
      Inst.Label(Local(0), Seq(Val.Local(lArr, NodeArray))),
      Inst.Let(
        lCall,
        Op.Call(
          CopyOfStaticTy,
          Val.Global(CopyOfStatic, Type.Ptr),
          Seq(Val.Local(lArr, NodeArray), Val.Int(8), ObjectArrayClassOf)
        ),
        Next.None
      ),
      Inst.Let(lIs, Op.Is(NodeArray, Val.Local(lCall, RefArray)), Next.None),
      Inst.If(Val.Local(lIs, Type.Bool), Next(lThen), Next(lElse)),
      Inst.Label(lThen, Seq.empty),
      Inst.Let(lCast, Op.As(NodeArray, Val.Local(lCall, RefArray)), Next.None),
      Inst.Ret(Val.Local(lCast, NodeArray)),
      Inst.Label(lElse, Seq.empty),
      Inst.Ret(Val.Null)
    )

    val recovered = BinaryDeserializer.recoverPreRev12ArrayClassOf(insts)
    assertEquals(ObjectArrayClassOf, extractCallClassArg(recovered, lCall))
  }

  @Test def preserveConditionalCrossBlockCastWithoutOpIs(): Unit = {
    val lArr = Local(1)
    val lFlag = Local(2)
    val lCall = Local(3)
    val lThen = Local(4)
    val lElse = Local(5)
    val lCast = Local(6)
    val insts = Seq(
      Inst.Label(
        Local(0),
        Seq(Val.Local(lArr, NodeArray), Val.Local(lFlag, Type.Bool))
      ),
      Inst.Let(
        lCall,
        Op.Call(
          CopyOfStaticTy,
          Val.Global(CopyOfStatic, Type.Ptr),
          Seq(Val.Local(lArr, NodeArray), Val.Int(8), ObjectArrayClassOf)
        ),
        Next.None
      ),
      Inst.If(Val.Local(lFlag, Type.Bool), Next(lThen), Next(lElse)),
      Inst.Label(lThen, Seq.empty),
      Inst.Let(lCast, Op.As(NodeArray, Val.Local(lCall, RefArray)), Next.None),
      Inst.Ret(Val.Local(lCast, NodeArray)),
      Inst.Label(lElse, Seq.empty),
      Inst.Ret(Val.Local(lCall, RefArray))
    )

    val recovered = BinaryDeserializer.recoverPreRev12ArrayClassOf(insts)
    assertEquals(ObjectArrayClassOf, extractCallClassArg(recovered, lCall))
  }

  @Test def currentRevisionDoesNotRewriteExplicitObjectArrayClassOf(): Unit = {
    val lArr = Local(1)
    val lCall = Local(2)
    val lCast = Local(3)
    val defn = Defn.Define(
      Attrs.None,
      Global.Member(
        Global.Top("example.Rev12Caller"),
        Sig.Method("f", Seq(NodeArray, NodeArray)).mangled
      ),
      Type.Function(Seq(NodeArray), NodeArray),
      Seq(
        Inst.Label(Local(0), Seq(Val.Local(lArr, NodeArray))),
        Inst.Let(
          lCall,
          Op.Call(
            CopyOfStaticTy,
            Val.Global(CopyOfStatic, Type.Ptr),
            Seq(Val.Local(lArr, NodeArray), Val.Int(8), ObjectArrayClassOf)
          ),
          Next.None
        ),
        Inst.Let(
          lCast,
          Op.As(NodeArray, Val.Local(lCall, RefArray)),
          Next.None
        ),
        Inst.Ret(Val.Local(lCast, NodeArray))
      )
    )

    val roundTripped = roundTripCurrentRevision(defn)
    assertEquals(
      ObjectArrayClassOf,
      extractCallClassArg(roundTripped.insts, lCall)
    )
  }

  /** Build a genuine NIR revision-11 buffer (where `T.ClassOfVal` encodes a
   *  `Globals` section offset rather than a `Types` section offset). Prepending
   *  a `Defn.Class` for `Rt.ObjectArray.name` places
   *  `Global.Top("scala.scalanative.runtime.ObjectArray")` at offset `0` in the
   *  `Globals` section, so replacing the `ClassOfVal` operand with LEB128 `0`
   *  and setting the header revision to `Versions.arrayTypesRevision - 1`
   *  produces a valid pre-revision-12 binary payload.
   */
  private def serializeAsRev11WithObjectArrayClassOf(
      defn: Defn.Define
  ): Array[Byte] = {
    val baos = new ByteArrayOutputStream()
    val anchor = Defn.Class(Attrs.None, Rt.ObjectArray.name, None, Seq.empty)
    new BinarySerializer(Channels.newChannel(baos)).serialize(Seq(anchor, defn))
    val bytes = baos.toByteArray
    val buf = ByteBuffer.wrap(bytes)
    val prelude = Prelude.readFrom(buf, "rev11-test")

    // Verify Global at offset 0 is indeed Global.Top(Rt.ObjectArray.name).
    assertEquals(Tags.TopGlobal, bytes(prelude.sections.globals))

    // Locate the single ClassOfVal entry in Vals and rewrite its operand to 0.
    val valsStart = prelude.sections.vals
    val valsEnd = prelude.sections.insts
    var cursor = valsStart
    var foundPos = -1
    var oldEnd = -1
    while (cursor < valsEnd && foundPos < 0) {
      if (bytes(cursor) == Tags.ClassOfVal) {
        buf.position(cursor + 1)
        var b: Byte = 0
        while ({ b = buf.get(); (b & 0x80) != 0 }) ()
        foundPos = cursor
        oldEnd = buf.position()
      }
      cursor += 1
    }
    assertTrue("Failed to locate ClassOfVal in Vals section", foundPos >= 0)

    val oldLen = oldEnd - (foundPos + 1)
    val delta = 1 - oldLen // LEB128(0) is 1 byte
    val out = new Array[Byte](bytes.length + delta)
    System.arraycopy(bytes, 0, out, 0, foundPos + 1)
    out(foundPos + 1) = 0.toByte
    System.arraycopy(
      bytes,
      oldEnd,
      out,
      foundPos + 2,
      bytes.length - oldEnd
    )
    val outBuf = ByteBuffer.wrap(out)
    outBuf.putInt(8, Versions.arrayTypesRevision - 1)
    // Header layout: magic(0), compat(4), rev(8), offsets(12), strings(16),
    // positions(20), globals(24), types(28), defns(32), vals(36), insts(40).
    outBuf.putInt(40, prelude.sections.insts + delta)
    out
  }

  @Test def deserializePreRev12BinaryRecoversArraysCopyOf(): Unit = {
    val lArr = Local(1)
    val lCall = Local(2)
    val lCast = Local(3)
    val defn = Defn.Define(
      Attrs.None,
      Global.Member(
        Global.Top("example.Rev11Caller"),
        Sig.Method("growIfNeeded", Seq(NodeArray, NodeArray)).mangled
      ),
      Type.Function(Seq(NodeArray), NodeArray),
      Seq(
        Inst.Label(Local(0), Seq(Val.Local(lArr, NodeArray))),
        Inst.Let(
          lCall,
          Op.Call(
            CopyOfStaticTy,
            Val.Global(CopyOfStatic, Type.Ptr),
            Seq(Val.Local(lArr, NodeArray), Val.Int(8), ObjectArrayClassOf)
          ),
          Next.None
        ),
        Inst.Let(
          lCast,
          Op.As(NodeArray, Val.Local(lCall, RefArray)),
          Next.None
        ),
        Inst.Ret(Val.Local(lCast, NodeArray))
      )
    )

    val rev11Bytes = serializeAsRev11WithObjectArrayClassOf(defn)
    val deserializer =
      new BinaryDeserializer(ByteBuffer.wrap(rev11Bytes), NIRSource.None)
    assertEquals(Versions.arrayTypesRevision - 1, deserializer.prelude.revision)
    val recovered = deserializer
      .deserialize()
      .collectFirst { case d: Defn.Define => d }
      .getOrElse(
        fail("Missing deserialized Defn.Define").asInstanceOf[Defn.Define]
      )
    assertEquals(
      Val.ClassOf(NodeArray),
      extractCallClassArg(recovered.insts, lCall)
    )
  }
}

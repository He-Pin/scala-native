package scala.scalanative
package runtime
package javalib

import scala.concurrent.duration.FiniteDuration

import scala.scalanative.annotation.alwaysinline
import scala.scalanative.runtime.Intrinsics

object Proxy {
  @alwaysinline
  def executeUncaughtExceptionHandler(
      handler: Thread.UncaughtExceptionHandler,
      thread: Thread,
      ex: java.lang.Throwable
  ): Unit = scala.scalanative.runtime.executeUncaughtExceptionHandler(
    handler = handler,
    thread = thread,
    throwable = ex
  )

  def GC_collect(): Unit = GC.collect()
  type GCWeakReferencesCollectedCallback = GC.WeakReferencesCollectedCallback
  def GC_setWeakReferencesCollectedCallback(
      callback: GCWeakReferencesCollectedCallback
  ): Unit = GC.setWeakReferencesCollectedCallback(callback)
  def GC_waitWeakRefsCollected(lastEpoch: Long): Long =
    GC.waitWeakRefsCollected(lastEpoch)
  def GC_notifyWeakRefsCollected(): Unit = GC.notifyWeakRefsCollected()

  def reachabilityFence(ref: AnyRef): Unit = GC.reachabilityFence(ref)
  def GC_Boehm_weakRefInit(field: RawPtr): Unit = GC.Boehm.weakRefInit(field)
  def GC_Boehm_weakRefGet(field: RawPtr): AnyRef =
    Intrinsics.castRawPtrToObject(GC.Boehm.weakRefGet(field))
  def GC_Boehm_weakRefClear(field: RawPtr): Unit = GC.Boehm.weakRefClear(field)

  def GC_WeakSlots_register(slots: RawPtr, count: RawSize): Boolean =
    GC.WeakSlots.register(slots, count)
  def GC_WeakSlots_unregister(slots: RawPtr): Unit =
    GC.WeakSlots.unregister(slots)
  def GC_pin(obj: RawPtr): Unit = GC.pin(obj)
  def GC_satbKeepAlive(ref: RawPtr): Unit = GC.satbKeepAlive(ref)
  def GC_Helix_weakRefGet(field: RawPtr): AnyRef =
    Intrinsics.castRawPtrToObject(GC.Helix.weakRefGet(field))
  def GC_Helix_weakRefRefersTo(field: RawPtr, obj: AnyRef): Boolean =
    GC.Helix.weakRefRefersTo(field, obj)
  @alwaysinline def GC_Helix_copyOfObjectArray(
      original: scala.Array[AnyRef],
      srcPos: Int,
      copyLength: Int,
      newLength: Int
  ): scala.Array[AnyRef] = {
    if (original == null) throw new NullPointerException()
    val srcPtr = Intrinsics.castObjectToRawPtr(original)
    // Preserve the exact runtime array class (which may be a linker-defined or
    // runtime-created subclass of ObjectArray).
    val arrcls = ObjectHeader.rtti(srcPtr)
    Intrinsics
      .castRawPtrToObject(
        GC.copyOfRefs(
          arrcls,
          srcPtr,
          Intrinsics.castIntToRawSizeUnsigned(srcPos),
          Intrinsics.castIntToRawSizeUnsigned(copyLength),
          Intrinsics.castIntToRawSizeUnsigned(newLength)
        )
      )
      .asInstanceOf[scala.Array[AnyRef]]
  }
  @alwaysinline def GC_Helix_copyOfBooleanArray(
      original: scala.Array[scala.Boolean],
      srcPos: Int,
      copyLength: Int,
      newLength: Int
  ): scala.Array[scala.Boolean] = {
    if (original == null) throw new NullPointerException()
    val srcPtr = Intrinsics.castObjectToRawPtr(original)
    val arrcls = Intrinsics.castObjectToRawPtr(classOf[BooleanArray])
    Intrinsics
      .castRawPtrToObject(
        GC.copyOfPrim(
          arrcls,
          srcPtr,
          Intrinsics.castIntToRawSizeUnsigned(srcPos),
          Intrinsics.castIntToRawSizeUnsigned(copyLength),
          Intrinsics.castIntToRawSizeUnsigned(newLength),
          Intrinsics.castIntToRawSize(1)
        )
      )
      .asInstanceOf[scala.Array[scala.Boolean]]
  }
  @alwaysinline def GC_Helix_copyOfByteArray(
      original: scala.Array[scala.Byte],
      srcPos: Int,
      copyLength: Int,
      newLength: Int
  ): scala.Array[scala.Byte] = {
    if (original == null) throw new NullPointerException()
    val srcPtr = Intrinsics.castObjectToRawPtr(original)
    val arrcls = Intrinsics.castObjectToRawPtr(classOf[ByteArray])
    Intrinsics
      .castRawPtrToObject(
        GC.copyOfPrim(
          arrcls,
          srcPtr,
          Intrinsics.castIntToRawSizeUnsigned(srcPos),
          Intrinsics.castIntToRawSizeUnsigned(copyLength),
          Intrinsics.castIntToRawSizeUnsigned(newLength),
          Intrinsics.castIntToRawSize(1)
        )
      )
      .asInstanceOf[scala.Array[scala.Byte]]
  }
  @alwaysinline def GC_Helix_copyOfCharArray(
      original: scala.Array[scala.Char],
      srcPos: Int,
      copyLength: Int,
      newLength: Int
  ): scala.Array[scala.Char] = {
    if (original == null) throw new NullPointerException()
    val srcPtr = Intrinsics.castObjectToRawPtr(original)
    val arrcls = Intrinsics.castObjectToRawPtr(classOf[CharArray])
    Intrinsics
      .castRawPtrToObject(
        GC.copyOfPrim(
          arrcls,
          srcPtr,
          Intrinsics.castIntToRawSizeUnsigned(srcPos),
          Intrinsics.castIntToRawSizeUnsigned(copyLength),
          Intrinsics.castIntToRawSizeUnsigned(newLength),
          Intrinsics.castIntToRawSize(2)
        )
      )
      .asInstanceOf[scala.Array[scala.Char]]
  }
  @alwaysinline def GC_Helix_copyOfShortArray(
      original: scala.Array[scala.Short],
      srcPos: Int,
      copyLength: Int,
      newLength: Int
  ): scala.Array[scala.Short] = {
    if (original == null) throw new NullPointerException()
    val srcPtr = Intrinsics.castObjectToRawPtr(original)
    val arrcls = Intrinsics.castObjectToRawPtr(classOf[ShortArray])
    Intrinsics
      .castRawPtrToObject(
        GC.copyOfPrim(
          arrcls,
          srcPtr,
          Intrinsics.castIntToRawSizeUnsigned(srcPos),
          Intrinsics.castIntToRawSizeUnsigned(copyLength),
          Intrinsics.castIntToRawSizeUnsigned(newLength),
          Intrinsics.castIntToRawSize(2)
        )
      )
      .asInstanceOf[scala.Array[scala.Short]]
  }
  @alwaysinline def GC_Helix_copyOfIntArray(
      original: scala.Array[scala.Int],
      srcPos: Int,
      copyLength: Int,
      newLength: Int
  ): scala.Array[scala.Int] = {
    if (original == null) throw new NullPointerException()
    val srcPtr = Intrinsics.castObjectToRawPtr(original)
    val arrcls = Intrinsics.castObjectToRawPtr(classOf[IntArray])
    Intrinsics
      .castRawPtrToObject(
        GC.copyOfPrim(
          arrcls,
          srcPtr,
          Intrinsics.castIntToRawSizeUnsigned(srcPos),
          Intrinsics.castIntToRawSizeUnsigned(copyLength),
          Intrinsics.castIntToRawSizeUnsigned(newLength),
          Intrinsics.castIntToRawSize(4)
        )
      )
      .asInstanceOf[scala.Array[scala.Int]]
  }
  @alwaysinline def GC_Helix_copyOfFloatArray(
      original: scala.Array[scala.Float],
      srcPos: Int,
      copyLength: Int,
      newLength: Int
  ): scala.Array[scala.Float] = {
    if (original == null) throw new NullPointerException()
    val srcPtr = Intrinsics.castObjectToRawPtr(original)
    val arrcls = Intrinsics.castObjectToRawPtr(classOf[FloatArray])
    Intrinsics
      .castRawPtrToObject(
        GC.copyOfPrim(
          arrcls,
          srcPtr,
          Intrinsics.castIntToRawSizeUnsigned(srcPos),
          Intrinsics.castIntToRawSizeUnsigned(copyLength),
          Intrinsics.castIntToRawSizeUnsigned(newLength),
          Intrinsics.castIntToRawSize(4)
        )
      )
      .asInstanceOf[scala.Array[scala.Float]]
  }
  @alwaysinline def GC_Helix_copyOfLongArray(
      original: scala.Array[scala.Long],
      srcPos: Int,
      copyLength: Int,
      newLength: Int
  ): scala.Array[scala.Long] = {
    if (original == null) throw new NullPointerException()
    val srcPtr = Intrinsics.castObjectToRawPtr(original)
    val arrcls = Intrinsics.castObjectToRawPtr(classOf[LongArray])
    Intrinsics
      .castRawPtrToObject(
        GC.copyOfPrim(
          arrcls,
          srcPtr,
          Intrinsics.castIntToRawSizeUnsigned(srcPos),
          Intrinsics.castIntToRawSizeUnsigned(copyLength),
          Intrinsics.castIntToRawSizeUnsigned(newLength),
          Intrinsics.castIntToRawSize(8)
        )
      )
      .asInstanceOf[scala.Array[scala.Long]]
  }
  @alwaysinline def GC_Helix_copyOfDoubleArray(
      original: scala.Array[scala.Double],
      srcPos: Int,
      copyLength: Int,
      newLength: Int
  ): scala.Array[scala.Double] = {
    if (original == null) throw new NullPointerException()
    val srcPtr = Intrinsics.castObjectToRawPtr(original)
    val arrcls = Intrinsics.castObjectToRawPtr(classOf[DoubleArray])
    Intrinsics
      .castRawPtrToObject(
        GC.copyOfPrim(
          arrcls,
          srcPtr,
          Intrinsics.castIntToRawSizeUnsigned(srcPos),
          Intrinsics.castIntToRawSizeUnsigned(copyLength),
          Intrinsics.castIntToRawSizeUnsigned(newLength),
          Intrinsics.castIntToRawSize(8)
        )
      )
      .asInstanceOf[scala.Array[scala.Double]]
  }
  @alwaysinline def GC_Helix_identityHashCode(obj: AnyRef): Int =
    if (obj == null) 0
    else HelixRuntime.identityHashCode(Intrinsics.castObjectToRawPtr(obj))

  def stringListSection(): RawPtr = StaticRoots.stringListSection()

  def claimShutdownOnExit(): Unit = MainThreadShutdownContext.claimExit()
  def claimShutdownOnSignal(): Boolean = MainThreadShutdownContext.claimSignal()
  def shutdownHasStarted(): Boolean = MainThreadShutdownContext.hasStarted
  def isSignalShutdown(): Boolean = !MainThreadShutdownContext.gracefully

  def stealWork(maxSteals: Int): Unit =
    concurrent.NativeExecutionContext.queueInternal.stealWork(maxSteals)
  def stealWork(timeout: FiniteDuration): Unit =
    concurrent.NativeExecutionContext.queueInternal.stealWork(timeout)

  def stackTraceIterator(): Iterator[StackTraceElement] =
    StackTrace.stackTraceIterator()

  def defaultVirtualThreadScheduler: VirtualThreadScheduler =
    VirtualThread.defaultScheduler

  def installBuiltinIOPoller(): Unit =
    IOPoller.builtin = scala.scalanative.runtime.io.BuiltinIOPoller
}

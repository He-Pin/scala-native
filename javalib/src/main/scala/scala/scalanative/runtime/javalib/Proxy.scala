package scala.scalanative
package runtime
package javalib

import scala.concurrent.duration.FiniteDuration

import scala.scalanative.annotation.alwaysinline
import scala.scalanative.meta.LinktimeInfo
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
  def GC_Jade_weakRefGet(field: RawPtr): AnyRef =
    Intrinsics.castRawPtrToObject(GC.Jade.weakRefGet(field))
  def GC_Jade_weakRefRefersTo(field: RawPtr, obj: AnyRef): Boolean =
    GC.Jade.weakRefRefersTo(field, obj)
  @alwaysinline def GC_Jade_arraycopyObjectArray(
      dst: AnyRef,
      src: AnyRef,
      srcPos: Int,
      length: Int
  ): Unit = {
    val dstPtr = Intrinsics.elemRawPtr(
      Intrinsics.castObjectToRawPtr(dst),
      MemoryLayout.Array.ValuesOffset
    )
    val srcPtr =
      if (srcPos == 0)
        Intrinsics.elemRawPtr(
          Intrinsics.castObjectToRawPtr(src),
          MemoryLayout.Array.ValuesOffset
        )
      else
        Intrinsics.elemRawPtr(
          Intrinsics.castObjectToRawPtr(src),
          Intrinsics.castLongToRawSize(
            MemoryLayout.Array.ValuesOffset.toLong +
              srcPos.toLong * Intrinsics
                .castRawSizeToInt(Intrinsics.sizeOf[RawPtr])
                .toLong
          )
        )
    GC.arraycopyRefs(
      dstPtr,
      srcPtr,
      Intrinsics.castIntToRawSizeUnsigned(length)
    )
  }
  @alwaysinline def GC_Jade_identityHashCode(obj: AnyRef): Int =
    if (obj == null) 0
    else if (LinktimeInfo.isCompactObjectHeadersEnabled ||
        LinktimeInfo.isMultithreadingEnabled) {
      val ptr = Intrinsics.castObjectToRawPtr(obj)
      val lw = Intrinsics.loadInt(
        Intrinsics.elemRawPtr(
          ptr,
          Intrinsics.castIntToRawSize(
            MemoryLayout.Object.IdentityHashWordOffset
          )
        )
      )
      val h = lw >>> 3
      if (h != 0 && (lw & 0x3) != 0x3) h
      else GC.Jade.identityHashCode(ptr)
    } else GC.Jade.identityHashCode(Intrinsics.castObjectToRawPtr(obj))

  def stringListSection(): RawPtr = StaticRoots.stringListSection()

  def disableGracefullShutdown(): Unit =
    MainThreadShutdownContext.gracefully = false

  def stealWork(maxSteals: Int): Unit =
    concurrent.NativeExecutionContext.queueInternal.stealWork(maxSteals)
  def stealWork(timeout: FiniteDuration): Unit =
    concurrent.NativeExecutionContext.queueInternal.stealWork(timeout)

  def stackTraceIterator(): Iterator[StackTraceElement] =
    StackTrace.stackTraceIterator()

  def defaultVirtualThreadScheduler: VirtualThreadScheduler =
    VirtualThread.defaultScheduler
}

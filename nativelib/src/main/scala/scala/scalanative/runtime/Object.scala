package scala.scalanative.runtime

import scala.scalanative.meta.LinktimeInfo
import scala.scalanative.meta.LinktimeInfo.isMultithreadingEnabled
import scala.scalanative.runtime.Intrinsics._
import scala.scalanative.runtime._
import scala.scalanative.unsigned._

// emmited as java.lang.Object
private[runtime] class _Object {
  @inline def __equals(that: _Object): scala.Boolean =
    this eq that

  @inline def __hashCode(): scala.Int = {
    val ptr = castObjectToRawPtr(this)
    if (LinktimeInfo.gc.isHelix) {
      if (LinktimeInfo.isCompactObjectHeadersEnabled || isMultithreadingEnabled) {
        val lw = loadInt(
          elemRawPtr(
            ptr,
            castIntToRawSize(MemoryLayout.Object.IdentityHashWordOffset)
          )
        )
        val h = lw >>> 3
        if (h != 0 && (lw & 0x3) != 0x3) h
        else GC.Helix.identityHashCode(ptr)
      } else GC.Helix.identityHashCode(ptr)
    } else {
      GC.pin(ptr)
      val addr = castRawPtrToLong(ptr)
      addr.toInt ^ (addr >> 32).toInt
    }
  }

  @inline def __toString(): String =
    getClass.getName + "@" + Integer.toHexString(hashCode)

  @inline def __getClass(): _Class[_] = {
    val rtti = ObjectHeader.rtti(castObjectToRawPtr(this))
    castRawPtrToObject(rtti).asInstanceOf[_Class[_]]
  }

  @inline def __notify(): Unit = if (isMultithreadingEnabled) {
    getMonitor(this)._notify()
  }

  @inline def __notifyAll(): Unit = if (isMultithreadingEnabled) {
    getMonitor(this)._notifyAll()
  }

  @inline def __wait(): Unit = if (isMultithreadingEnabled) {
    getMonitor(this)._wait()
  }

  @inline def __wait(timeout: scala.Long): Unit = if (isMultithreadingEnabled) {
    getMonitor(this)._wait(timeout)
  }

  @inline def __wait(timeout: scala.Long, nanos: Int): Unit =
    if (isMultithreadingEnabled) {
      getMonitor(this)._wait(timeout, nanos)
    }

  protected def __clone(): _Object = this match {
    case _: java.lang.Cloneable =>
      val cls = __getClass()
      val size = cls.size
      val clone =
        GC.alloc(cls.asInstanceOf[Class[_]], castIntToRawSizeUnsigned(size))
      val src = castObjectToRawPtr(this)
      ffi.memcpy(clone, src, Intrinsics.castIntToRawSize(size))
      if (isMultithreadingEnabled ||
          (LinktimeInfo.gc.isHelix &&
          LinktimeInfo.isCompactObjectHeadersEnabled)) {
        // Reset object monitor and any header-stored Helix identity hash
        storeInt(
          elemRawPtr(
            clone,
            castIntToRawSize(MemoryLayout.Object.IdentityHashWordOffset)
          ),
          0
        )
      }
      if (LinktimeInfo.gc.isHelix) {
        GC.cloneBarrier(clone, src, Intrinsics.castIntToRawSizeUnsigned(size))
      }
      castRawPtrToObject(clone).asInstanceOf[_Object]
    case _ =>
      throw new CloneNotSupportedException(
        s"${this.getClass().getName()} does not implement java.lang.Cloneable interface"
      )
  }

  protected def __finalize(): Unit = ()
}

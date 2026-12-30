package scala.scalanative.runtime

import java.util.concurrent.atomic.{
  AtomicIntegerFieldUpdater, AtomicLongFieldUpdater, AtomicReferenceFieldUpdater
}

import scala.scalanative.annotation.alwaysinline
import scala.scalanative.concurrent._
import scala.scalanative.concurrent.atomic.MemoryOrder
import scala.scalanative.runtime.NativeVarHandle.FieldBinding
import scala.scalanative.unsafe.Ptr

private class AtomicFieldUpdater {}
object AtomicFieldUpdater {
  def createIntegerFieldUpdater[T <: AnyRef](
      binding: AnyRef => Ptr[Int]
  ): AtomicIntegerFieldUpdater[T] =
    new AtomicIntegerFieldUpdater.Impl[T](binding)

  def createLongFieldUpdater[T <: AnyRef](
      binding: AnyRef => Ptr[Long]
  ): AtomicLongFieldUpdater[T] = new AtomicLongFieldUpdater.Impl[T](binding)

  def createReferenceFieldUpdater[T <: AnyRef, V <: AnyRef](
      binding: AnyRef => Ptr[V]
  ): AtomicReferenceFieldUpdater[T, V] =
    new AtomicReferenceFieldUpdater.Impl[T, V](binding)

  def createIntegerFieldUpdater[T <: AnyRef](
      binding: FieldBinding
  ): AtomicIntegerFieldUpdater[T] =
    new IntImpl[T](binding)

  def createLongFieldUpdater[T <: AnyRef](
      binding: FieldBinding
  ): AtomicLongFieldUpdater[T] =
    new LongImpl[T](binding)

  def createReferenceFieldUpdater[T <: AnyRef, V <: AnyRef](
      binding: FieldBinding
  ): AtomicReferenceFieldUpdater[T, V] =
    new RefImpl[T, V](binding)

  private final class IntImpl[T <: AnyRef](binding: FieldBinding)
      extends AtomicIntegerFieldUpdater[T] {
    @alwaysinline private def atomic(obj: T) = {
      if (obj == null) throw new ClassCastException()
      new AtomicInt(binding.pointer(obj))
    }
    def compareAndSet(obj: T, expect: Int, update: Int): Boolean =
      atomic(obj).compareAndSet(expect, update)
    def weakCompareAndSet(obj: T, expect: Int, update: Int): Boolean =
      atomic(obj).weakCompareAndSet(expect, update)
    def set(obj: T, value: Int): Unit = atomic(obj).store(value)
    def lazySet(obj: T, value: Int): Unit =
      atomic(obj).store(value, MemoryOrder.Release)
    def get(obj: T): Int = atomic(obj).load()
  }

  private final class LongImpl[T <: AnyRef](binding: FieldBinding)
      extends AtomicLongFieldUpdater[T] {
    @alwaysinline private def atomic(obj: T) = {
      if (obj == null) throw new ClassCastException()
      new AtomicLong(binding.pointer(obj))
    }
    def compareAndSet(obj: T, expect: Long, update: Long): Boolean =
      atomic(obj).compareAndSet(expect, update)
    def weakCompareAndSet(obj: T, expect: Long, update: Long): Boolean =
      atomic(obj).weakCompareAndSet(expect, update)
    def set(obj: T, value: Long): Unit = atomic(obj).store(value)
    def lazySet(obj: T, value: Long): Unit =
      atomic(obj).store(value, MemoryOrder.Release)
    def get(obj: T): Long = atomic(obj).load()
  }

  private final class RefImpl[T <: AnyRef, V <: AnyRef](binding: FieldBinding)
      extends AtomicReferenceFieldUpdater[T, V] {
    @alwaysinline private def atomic(obj: T) = {
      if (obj == null) throw new ClassCastException()
      new AtomicRef[AnyRef](binding.pointer(obj))
    }
    def compareAndSet(obj: T, expect: V, update: V): Boolean =
      atomic(obj).compareAndSet(expect, update)
    def weakCompareAndSet(obj: T, expect: V, update: V): Boolean =
      atomic(obj).weakCompareAndSet(expect, update)
    def set(obj: T, value: V): Unit = atomic(obj).store(value)
    def lazySet(obj: T, value: V): Unit =
      atomic(obj).store(value, MemoryOrder.Release)
    def get(obj: T): V = atomic(obj).load().asInstanceOf[V]
  }
}

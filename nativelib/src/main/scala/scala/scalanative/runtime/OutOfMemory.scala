package scala.scalanative.runtime

import scala.scalanative.unsafe.exported

private[runtime] object OutOfMemory {
  final val HeapSpaceMessage = "Scala Native heap space"
  final val StallTimeoutMessage = "Allocation stall timeout exceeded"

  private var fallback: OutOfMemoryError = _
  private var stallTimeoutFallback: OutOfMemoryError = _

  def preallocateFallback(): Unit = {
    val error = createError()
    error.asInstanceOf[Throwable].clearStackTrace()
    fallback = error

    val timeoutError = createStallTimeoutError()
    timeoutError.asInstanceOf[Throwable].clearStackTrace()
    stallTimeoutFallback = timeoutError
  }

  @exported("scalanative_createOutOfMemoryError")
  def createError(): OutOfMemoryError = new OutOfMemoryError(
    HeapSpaceMessage
  )

  @exported("scalanative_createAllocStallTimeoutError")
  def createStallTimeoutError(): OutOfMemoryError = new OutOfMemoryError(
    StallTimeoutMessage
  )

  def isFallback(error: Throwable): Boolean = {
    val ref = error.asInstanceOf[AnyRef]
    (ref eq fallback) || (ref eq stallTimeoutFallback)
  }

  def isStallTimeout(error: java.lang.Throwable): Boolean =
    (error ne null) &&
      ((error.asInstanceOf[AnyRef] eq stallTimeoutFallback) ||
      (error.isInstanceOf[OutOfMemoryError] &&
      (error.getMessage() == StallTimeoutMessage)))

  @exported("scalanative_throwOutOfMemoryErrorFallback")
  def throwFallback(): Unit = throw fallback

  @exported("scalanative_throwAllocStallTimeoutErrorFallback")
  def throwStallTimeoutFallback(): Unit = throw stallTimeoutFallback
}

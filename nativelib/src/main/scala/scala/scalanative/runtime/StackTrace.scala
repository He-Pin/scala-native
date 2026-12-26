package scala.scalanative.runtime

import java.util.Arrays
import java.util.concurrent.atomic.AtomicReferenceArray

import scala.collection.mutable

import scala.scalanative.meta.LinktimeInfo
import scala.scalanative.unsafe._
import scala.scalanative.unsigned._

private[runtime] object StackTrace {

  /** The frames of the calling thread, innermost first, each described when it
   *  is asked for: finding the names of a frame is the expensive part.
   *
   *  The stack is walked here, not as the iterator advances: by then this
   *  method has returned, and a walk that starts in its frame reads the
   *  registers saved there from memory that later calls have reused.
   */
  @noinline def stackTraceIterator(): Iterator[StackTraceElement] = {
    val raw = currentRawStackTrace()
    new Iterator[StackTraceElement] {
      private var idx = 0
      override def hasNext: Boolean = idx < raw.length
      override def next(): StackTraceElement = {
        if (!hasNext) throw new NoSuchElementException("no more stack frames")
        val addr = raw(idx)
        idx += 1
        lookupOrCreateElement(addr)
      }
    }
      .dropWhile { elem =>
        elem.getClassName.startsWith("scala.scalanative.runtime.") ||
        elem.getClassName.contains("scala.collection.")
      }
  }

  private[runtime] type InstructionPointer = Long

  // The JVM limit, also MAX_FRAMES in framePointerWalk.c
  private[runtime] final val MaxFrames = 1024

  @extern private[runtime] object framePointers {

    /** See framePointerWalk.c, -1 where frame pointers are not kept */
    @name("scalanative_frame_pointer_walk")
    def walk(out: RawPtr): CInt = extern
  }

  @noinline private[runtime] def currentRawStackTrace()
      : scala.Array[InstructionPointer] = {
    def emptyStackTrace = scala.Array.emptyLongArray

    if (LinktimeInfo.asanEnabled)
      return emptyStackTrace

    val thread = NativeThread.currentNativeThread
    if ((thread ne null) && thread.isFillingStackTrace)
      return emptyStackTrace

    // Like the first unwind.step below, the walk skips this frame
    val frames = Intrinsics.stackalloc[RawPtr]()
    val count = framePointers.walk(frames)
    if (count >= 0) {
      // The walk fills a buffer of the thread, which a capture during the
      // allocation of the copy, e.g. by a Cleaner action, would overwrite
      if (thread ne null) thread.isFillingStackTrace = true
      try {
        return LongArray
          .snapshot(count, Intrinsics.loadRawPtr(frames))
          .asInstanceOf[scala.Array[Long]]
      } finally {
        if (thread ne null) thread.isFillingStackTrace = false
      }
    }

    if (null eq thread)
      return emptyStackTrace

    // Allocate unwind cursor/context off-heap for the duration of the walk so
    // threads never permanently pin GC heap regions or leak TLS buffers.
    val cursorSize = alignUp16(unwind.sizeOfCursor)
    val contextSize = alignUp16(unwind.sizeOfContext)
    val totalSize = cursorSize + contextSize
    val rawBuf = ffi.malloc(Intrinsics.castIntToRawSizeUnsigned(totalSize))
    if (rawBuf == null)
      return emptyStackTrace

    val bufPtr = fromRawPtr[Byte](rawBuf)
    val cursor = bufPtr
    val context = bufPtr + cursorSize
    val ip = Intrinsics.stackalloc[RawSize]()
    try {
      thread.isFillingStackTrace = true
      ffi.memset(rawBuf, 0, Intrinsics.castIntToRawSizeUnsigned(totalSize))
      if (unwind.get_context(context) < 0)
        return emptyStackTrace
      if (unwind.init_local(cursor, context) < 0)
        return emptyStackTrace

      var buffer = new scala.Array[Long](32)
      var count = 0
      var frames = 0
      while (unwind.step(cursor) > 0 && frames < MaxFrames) {
        frames += 1
        if (unwind.get_reg(cursor, unwind.UNW_REG_IP, ip) == 0) {
          if (count == buffer.length)
            buffer = Arrays.copyOf(buffer, count * 2)
          buffer(count) = Intrinsics.castRawSizeToLongUnsigned(
            Intrinsics.loadRawSize(ip)
          )
          count += 1
        }
      }
      Arrays.copyOf(buffer, count)
    } finally {
      thread.isFillingStackTrace = false
      ffi.free(rawBuf)
    }

  }

  private[runtime] def materializeStackTrace(
      raw: scala.Array[Long]
  ): scala.Array[StackTraceElement] = {
    def emptyStackTrace = new scala.Array[StackTraceElement](0)
    if (raw.isEmpty)
      return emptyStackTrace

    val buffer = scala.Array.newBuilder[StackTraceElement]
    buffer.sizeHint(raw.length)

    var ipIdx = 0
    while (ipIdx < raw.length) {
      val addr = raw(ipIdx)

      /* Creates a stack trace element. Finding a name of the symbol for
       * current function is expensive, so we cache stack trace elements
       * based on current instruction pointer.
       */
      val elem = lookupOrCreateElement(addr)
      buffer += elem

      // Stack trace cleanup
      if (ipIdx < 4) {
        if (elem.getClassName.startsWith("scala.scalanative.runtime.")) {
          val shouldClear =
            (elem.getClassName == "scala.scalanative.runtime.Throwable" && {
              elem.getMethodName == "fillInStackTrace" || elem.getMethodName == "<init>"
            })
          if (shouldClear) buffer.clear()
        }
      }
      ipIdx += 1
    }

    buffer.result()
  }

  // Used only on Windows where we are forced to use the exactly the same context/cursor
  @noinline def currentStackTrace(): scala.Array[StackTraceElement] = {
    def emptyStackTrace = new scala.Array[StackTraceElement](0)
    // Used to prevent filling stacktraces inside `currentStackTrace` which might lead to infinite loop
    val thread = NativeThread.currentNativeThread
    if (null eq thread)
      return emptyStackTrace
    if (thread.isFillingStackTrace)
      return emptyStackTrace
    if (LinktimeInfo.asanEnabled)
      return emptyStackTrace

    val cursorSize = alignUp16(unwind.sizeOfCursor)
    val contextSize = alignUp16(unwind.sizeOfContext)
    val totalSize = cursorSize + contextSize
    val rawBuf = ffi.malloc(Intrinsics.castIntToRawSizeUnsigned(totalSize))
    if (rawBuf == null)
      return emptyStackTrace

    val bufPtr = fromRawPtr[Byte](rawBuf)
    val cursor = bufPtr
    val context = bufPtr + cursorSize
    val ip = Intrinsics.stackalloc[RawSize]()
    try {
      thread.isFillingStackTrace = true
      ffi.memset(rawBuf, 0, Intrinsics.castIntToRawSizeUnsigned(totalSize))
      val buffer = scala.Array.newBuilder[StackTraceElement]
      if (unwind.get_context(context) < 0)
        return emptyStackTrace
      if (unwind.init_local(cursor, context) < 0)
        return emptyStackTrace
      var frames = 0
      while (unwind.step(cursor) > 0 && frames < MaxFrames) {
        frames += 1
        if (unwind.get_reg(cursor, unwind.UNW_REG_IP, ip) == 0) {
          val addr =
            Intrinsics.castRawSizeToLongUnsigned(Intrinsics.loadRawSize(ip))
          /* Creates a stack trace element. Finding a name of the symbol for
           * current function is expensive, so we cache stack trace elements
           * based on current instruction pointer.
           */
          val elem = lookupOrCreateElement(addr)
          buffer += elem

          if (frames < 4) {
            if (elem.getClassName.startsWith("scala.scalanative.runtime.")) {
              val shouldClear =
                (elem.getClassName == "scala.scalanative.runtime.StackTrace$" && elem.getMethodName == "currentStackTrace") ||
                  (elem.getClassName == "scala.scalanative.runtime.Throwable" && {
                    elem.getMethodName == "fillInStackTrace" || elem.getMethodName == "<init>"
                  })
              if (shouldClear) buffer.clear()
            }
          }
        }
      }

      buffer.result()
    } finally {
      thread.isFillingStackTrace = false
      ffi.free(rawBuf)
    }
  }

  @resolvedAtLinktime
  private def hasDebugInfo: Boolean =
    (LinktimeInfo.isApple || LinktimeInfo.isLinux || LinktimeInfo.isWindows) &&
      !LinktimeInfo.is32BitPlatform &&
      LinktimeInfo.sourceLevelDebuging.generateFunctionSourcePositions

  private def makeStackTraceElement(ip: Long): StackTraceElement = {
    val position =
      if (hasDebugInfo) Backtrace.decodePosition(ip)
      else Backtrace.Position.empty

    def withNameFromDWARF() = {
      // SymbolFormatter accepts both ordinary and decorated linkage names.
      parseStackTraceElement(position.linkageName, position)
    }

    def withNameFromUnwind() = {
      val symbolRaw = Intrinsics.stackalloc[CChar](
        Intrinsics.castIntToRawSizeUnsigned(Context.SymbolMaxLength)
      )
      ffi.memset(
        symbolRaw,
        0,
        Intrinsics.castIntToRawSizeUnsigned(Context.SymbolMaxLength)
      )
      val symbol: CString = fromRawPtr(symbolRaw)
      val offset = Intrinsics.stackalloc[Long]()
      // Use address-based lookup instead of cursor-based.
      // This is required for materializeStackTrace where the cursor
      // is not at the correct stack frame position.
      unwind.get_proc_name_by_ip(
        Intrinsics.castLongToRawSize(ip),
        symbol,
        Intrinsics.castIntToRawSize(Context.SymbolMaxLength),
        offset
      )
      // Make sure the name is definitely 0-terminated.
      // Unmangler is going to use strlen on this name and its
      // behavior is not defined for non-zero-terminated strings.
      symbol(Context.SymbolMaxLength - 1) = 0.toByte

      parseStackTraceElement(symbol, position)
    }

    if (hasDebugInfo) {
      if (position.linkageName != null) withNameFromDWARF()
      else withNameFromUnwind()
    } else withNameFromUnwind()
  }

  private def parseStackTraceElement(
      sym: CString,
      position: Backtrace.Position
  ): StackTraceElement = {
    val classNameRaw = Intrinsics.stackalloc[CChar](
      Intrinsics.castIntToRawSizeUnsigned(Context.ClassNameMaxLength)
    )
    val methodNameRaw = Intrinsics.stackalloc[CChar](
      Intrinsics.castIntToRawSizeUnsigned(Context.MethodNameMaxLength)
    )
    ffi.memset(
      classNameRaw,
      0,
      Intrinsics.castIntToRawSizeUnsigned(Context.ClassNameMaxLength)
    )
    ffi.memset(
      methodNameRaw,
      0,
      Intrinsics.castIntToRawSizeUnsigned(Context.MethodNameMaxLength)
    )
    val className: CString = fromRawPtr(classNameRaw)
    val methodName: CString = fromRawPtr(methodNameRaw)
    SymbolFormatter.fromSymbol(
      sym = sym,
      classNameOut = className,
      methodNameOut = methodName,
      nameCapacity = Context.NameMaxLength
    )
    new StackTraceElement(
      fromCString(className),
      fromCString(methodName),
      position.filename,
      position.line
    )
  }

  @inline private def alignUp16(size: Int): Int =
    (size + 15) & ~15

  private final val MaxLocalCacheSize = 512
  private final val GlobalCacheShift = 10
  private final val GlobalCacheSize = 1 << GlobalCacheShift
  private final val GlobalCacheMask = GlobalCacheSize - 1

  private final class GlobalCacheEntry(
      val ip: Long,
      val elem: StackTraceElement
  )

  // Shared lock-free direct-mapped L2 cache gives newly spawned threads O(1)
  // symbolication hits without InheritableThreadLocal copying or GC.pin.
  private val globalCache =
    new AtomicReferenceArray[GlobalCacheEntry](GlobalCacheSize)

  private val localCache = new ThreadLocal[mutable.LongMap[StackTraceElement]] {
    override protected def initialValue(): mutable.LongMap[StackTraceElement] =
      mutable.LongMap.empty
  }

  private def lookupOrCreateElement(addr: Long): StackTraceElement = {
    val tlCache = localCache.get()
    val local = tlCache.getOrNull(addr)
    if (local ne null) return local

    val slot =
      ((addr * 0x9e3779b97f4a7c15L) >>> (64 - GlobalCacheShift)).toInt & GlobalCacheMask
    val shared = globalCache.get(slot)
    val elem =
      if ((shared ne null) && shared.ip == addr) shared.elem
      else {
        val created = makeStackTraceElement(addr)
        globalCache.set(slot, new GlobalCacheEntry(addr, created))
        created
      }

    if (tlCache.size >= MaxLocalCacheSize) {
      tlCache.clear()
    }
    tlCache.update(addr, elem)
    elem
  }

  private object Context {
    final val SymbolMaxLength = 512
    final val NameMaxLength = 256
    final val ClassNameMaxLength = NameMaxLength
    final val MethodNameMaxLength = NameMaxLength
  }
}

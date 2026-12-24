package helixbench

import java.util.concurrent.atomic.{AtomicBoolean, AtomicLong, AtomicReference}

/** Realistic Pekko Streams / Kafka / Columnar Medium-Buffer Pool workload.
 *
 *  Continuously allocates & rotates bimodal `(0.5 * regionSize, 2.0 *
 *  regionSize]` `Array[Byte]` data frames (`OLD_LEAF` zero-card-scan) and
 *  pointer-bearing `Array[AnyRef]` batch index tables (holding fresh Young
 *  `RecordMeta` leaves across head/mid/tail slots to stress cross-base-region
 *  card scanning, Phase 4 4x Super-Region evacuation, and 4-slot best-fit tail
 *  packing).
 *
 *  Usage: MediumBufBench <liveMB> <regionKB> <durationSec> <threads>
 */
object MediumBufBench {
  final class RecordMeta(val seq: Long, val tag: Int, val payload: Long)

  final class ByteFrame(val seq: Long, val data: Array[Byte]) {
    def check(): Boolean = {
      val len = data.length
      if (len < 2) false
      else {
        val b0 = (seq & 0xffL).toByte
        val b1 = ((seq >>> 8) ^ 0x5aL).toByte
        data(0) == b0 && data(len - 1) == b1
      }
    }
  }

  final class IndexBatch(val seq: Long, val refs: Array[AnyRef]) {
    def check(): Boolean = {
      val len = refs.length
      if (len < 4) false
      else {
        val h = refs(0).asInstanceOf[RecordMeta]
        val m = refs(len >>> 1).asInstanceOf[RecordMeta]
        val t = refs(len - 1).asInstanceOf[RecordMeta]
        h != null && m != null && t != null &&
          h.seq == seq && m.seq == seq + 1L && t.seq == seq + 2L
      }
    }
  }

  private def nextXorShift(x0: Long): Long = {
    var x = x0
    x ^= x << 13
    x ^= x >>> 7
    x ^= x << 17
    x
  }

  def main(args: Array[String]): Unit = {
    val liveMB = if (args.length >= 1) args(0).toInt else 36
    val regionKB = if (args.length >= 2) args(1).toInt else 256
    val durationSec = if (args.length >= 3) args(2).toInt else 6
    val numThreads = if (args.length >= 4) args(3).toInt else 4
    require(liveMB > 0, s"liveMB must be > 0, got $liveMB")
    require(regionKB >= 128, s"regionKB must be >= 128, got $regionKB")
    require(durationSec > 0, s"durationSec must be > 0, got $durationSec")
    require(numThreads > 0, s"numThreads must be > 0, got $numThreads")

    val regBytes = regionKB * 1024
    // Bimodal `(0.55R, 0.72R, 1.18R, 1.56R)` ByteFrame sizes (exact 4x Medium
    // Super-Region sweet spot; naive Humongous wastes 35-48% RSS here).
    val byteSizes = Array(
      (regBytes.toLong * 55L / 100L).toInt,
      (regBytes.toLong * 72L / 100L).toInt,
      (regBytes.toLong * 118L / 100L).toInt,
      (regBytes.toLong * 156L / 100L).toInt
    )
    // `Array[AnyRef]` length sized to `~1.15 * regionSize` on wide 8B refs AND
    // `~0.575 * regionSize` on 4B compressed refs — hits `(0.5R, 2.0R]` in BOTH
    // builds and crosses base-region boundaries!
    val refBatchLen = ((regBytes.toLong * 115L / 100L) / 8L).toInt
    val avgFrameBytes =
      ((byteSizes(0).toLong + byteSizes(1) + byteSizes(2) + byteSizes(
        3
      )) * 3L / 16L) +
        (refBatchLen.toLong * 8L / 4L)

    val targetLiveBytes = liveMB.toLong * 1024L * 1024L
    val totalSlots = math.max(
      numThreads * 4,
      (targetLiveBytes / math.max(1L, avgFrameBytes)).toInt
    )
    val slotsPerThread = math.max(4, totalSlots / numThreads)

    val rings =
      Array.tabulate(numThreads)(_ => new Array[AnyRef](slotsPerThread))
    val totalFrames = new AtomicLong(0L)
    val totalBytes = new AtomicLong(0L)
    val corruptions = new AtomicLong(0L)
    val stop = new AtomicBoolean(false)
    val workerFailure = new AtomicReference[Throwable](null)

    def makeFrame(seq: Long, kindIdx: Int): (AnyRef, Long) = {
      if ((kindIdx & 3) == 3) {
        val arr = new Array[AnyRef](refBatchLen)
        val mid = refBatchLen >>> 1
        arr(0) = new RecordMeta(seq, kindIdx, seq * 31L)
        arr(mid) = new RecordMeta(seq + 1L, kindIdx, seq * 37L)
        arr(refBatchLen - 1) = new RecordMeta(seq + 2L, kindIdx, seq * 41L)
        // Touch 16 sparse interior entries with fresh Young metadata so
        // cross-region Old->Young card marks exercise all cards of the batch.
        var k = 64
        while (k < refBatchLen - 1) {
          arr(k) = new RecordMeta(seq + k.toLong, kindIdx, k.toLong)
          k += math.max(64, refBatchLen / 16)
        }
        (new IndexBatch(seq, arr), refBatchLen.toLong * 8L + 512L)
      } else {
        // Decorrelate size class from `(kindIdx & 3)` so all 4 bimodal classes
        // populate both Phase 1 warm-up and Phase 2 steady-state churn.
        val sz = byteSizes(((seq ^ (seq >>> 2)).toInt & 3))
        val buf = new Array[Byte](sz)
        buf(0) = (seq & 0xffL).toByte
        buf(sz - 1) = ((seq >>> 8) ^ 0x5aL).toByte
        // Light touch every 32 KiB to fault pages deterministically like real
        // I/O buffers without turning the benchmark into memset-only noise.
        var p = 4096
        val fill = (seq & 0x7fL).toByte
        while (p < sz - 1) {
          buf(p) = fill
          p += 32768
        }
        (new ByteFrame(seq, buf), sz.toLong + 32L)
      }
    }

    def checkSlot(obj: AnyRef): Boolean = obj match {
      case bf: ByteFrame  => bf.check()
      case ib: IndexBatch => ib.check()
      case _              => false
    }

    // Phase 1: Parallel warm-up fill of the live working set.
    val warmT0 = System.nanoTime()
    val warmThreads = Array.tabulate(numThreads) { tid =>
      val th = new Thread(new Runnable {
        def run(): Unit = {
          try {
            val ring = rings(tid)
            var seq = (tid.toLong + 1L) << 32
            var i = 0
            while (i < slotsPerThread && !stop.get()) {
              val (frame, _) = makeFrame(seq, i)
              ring(i) = frame
              seq += 1L
              i += 1
            }
          } catch {
            case ex: Throwable =>
              workerFailure.compareAndSet(null, ex)
              stop.set(true)
          }
        }
      })
      th.start()
      th
    }
    warmThreads.foreach(_.join())
    val warmErr = workerFailure.get()
    if (warmErr != null) {
      warmErr.printStackTrace(System.err)
      System.exit(3)
    }
    val fillMs = (System.nanoTime() - warmT0) / 1e6

    // Phase 2: Timed steady-state concurrent medium-buffer churn.
    val t0 = System.nanoTime()
    val workers = Array.tabulate(numThreads) { tid =>
      val th = new Thread(new Runnable {
        def run(): Unit = {
          try {
            val ring = rings(tid)
            var rng = 0x9e3779b97f4a7c15L ^ (tid.toLong * 0xbf58476d1ce4e5b9L)
            var seq = ((tid.toLong + 1L) << 32) + slotsPerThread.toLong
            var localFrames = 0L
            var localBytes = 0L
            var localBad = 0L
            var cursor = 0
            while (!stop.get()) {
              val old = ring(cursor)
              if (old != null && !checkSlot(old)) localBad += 1L
              rng = nextXorShift(rng)
              val (fresh, bytes) = makeFrame(seq, (rng & 7L).toInt)
              ring(cursor) = fresh
              // Also refresh a Young child pointer in an adjacent retained
              // IndexBatch (if present) to generate ongoing Old->Young card writes.
              val peerIdx = (cursor + 1) % slotsPerThread
              ring(peerIdx) match {
                case ib: IndexBatch =>
                  val last = ib.refs.length - 1
                  ib.refs(last) = new RecordMeta(ib.seq + 2L, 99, seq)
                case _ => ()
              }
              seq += 1L
              localFrames += 1L
              localBytes += bytes
              cursor += 1
              if (cursor >= slotsPerThread) cursor = 0
            }
            totalFrames.addAndGet(localFrames)
            totalBytes.addAndGet(localBytes)
            corruptions.addAndGet(localBad)
          } catch {
            case ex: Throwable =>
              workerFailure.compareAndSet(null, ex)
              stop.set(true)
          }
        }
      })
      th.start()
      th
    }

    try Thread.sleep(durationSec.toLong * 1000L)
    finally {
      stop.set(true)
      workers.foreach(_.join())
    }
    val runErr = workerFailure.get()
    if (runErr != null) {
      runErr.printStackTrace(System.err)
      System.exit(3)
    }
    val elapsedMs = (System.nanoTime() - t0) / 1e6

    // Phase 3: Final integrity sweep across all retained live buffers.
    var finalBad = 0L
    var t = 0
    while (t < numThreads) {
      val ring = rings(t)
      var i = 0
      while (i < slotsPerThread) {
        if (!checkSlot(ring(i))) finalBad += 1L
        i += 1
      }
      t += 1
    }
    val totalBad = corruptions.get() + finalBad

    val frames = totalFrames.get()
    val allocMB = totalBytes.get().toDouble / (1024.0 * 1024.0)
    val mbPerSec =
      if (elapsedMs > 0.0) allocMB / (elapsedMs / 1000.0) else 0.0

    println(
      f"""RESULT_JSON {"live_mb":$liveMB,"region_kb":$regionKB,"threads":$numThreads,"slots":${slotsPerThread * numThreads},"fill_ms":$fillMs%.2f,"elapsed_ms":$elapsedMs%.2f,"frames":$frames,"alloc_mb":$allocMB%.2f,"throughput_mbs":$mbPerSec%.1f,"corruptions":$totalBad}"""
    )
    if (totalBad != 0L) System.exit(2)
  }
}

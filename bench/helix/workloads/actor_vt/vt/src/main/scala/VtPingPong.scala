package helixbench

import java.util.concurrent.CountDownLatch
import java.util.concurrent.atomic.{
  AtomicBoolean, AtomicInteger, AtomicLong, AtomicReference
}
import java.util.concurrent.locks.LockSupport

/** Real `delimcc_oneshot` Parked Virtual-Thread Ping-Pong benchmark.
 *
 *  Uses JDK-21 `Thread.startVirtualThread` backed by Scala Native's
 *  `delimcc_oneshot.c` SuspendedStacks:
 *    - 90%+ dormant virtual threads parked via `LockSupport.park()`, each
 *      holding a stack-exclusive `VtAnchor` object ONLY in its suspended stack
 *      frame (testing Init-Young O(1) youngCleanHandle skip, Init-Old-Mark SATB
 *      VT snapshots, and Final-Mark O(1) dormant VT skip).
 *    - Periodic unpark/re-park storms waking 1% of dormant VTs every 50 ms so
 *      VTs unpark DURING concurrent Old Phase 1 marking, allocate/mutate their
 *      stack-exclusive anchor, and re-park.
 *    - Active ping-pong VT pairs exchanging fresh messages + byte[] payloads
 *      via `LockSupport.unpark` / `park` to drive continuous Young + Old GC.
 */
object VtPingPong {

  final class VtAnchor(
      val id: Int,
      val magic: Long,
      var wakes: Int,
      var payload: Array[Byte]
  )

  final class VtMsg(
      val seq: Long,
      val payload: Array[Byte]
  )

  final class PairChannel {
    val slotAtoB = new AtomicReference[VtMsg | Null](null)
    val slotBtoA = new AtomicReference[VtMsg | Null](null)
    @volatile var threadA: Thread | Null = null
    @volatile var threadB: Thread | Null = null
  }

  private def expectedMagic(id: Int): Long =
    0x5a5a0000L ^ (id.toLong * 0x9e3779b9L)

  def main(args: Array[String]): Unit = {
    val numVtsArg = if (args.length > 0) args(0).toInt else 4000
    val durationSec = if (args.length > 1) args(1).toInt else 6
    val activePairsArg = if (args.length > 2) args(2).toInt else 128
    val unparkBurstPct = if (args.length > 3) args(3).toInt else 1

    val activePairs =
      Math.max(1, Math.min(activePairsArg, Math.max(1, numVtsArg / 4)))
    val activeVts = activePairs * 2
    val dormantCount = Math.max(0, numVtsArg - activeVts)
    val totalVts = dormantCount + activeVts

    val stopFlag = new AtomicBoolean(false)
    val parkedLatch = new CountDownLatch(dormantCount)
    val activeReadyLatch = new CountDownLatch(activeVts)
    val startGate = new CountDownLatch(1)
    val doneLatch = new CountDownLatch(totalVts)
    val corruptions = new AtomicInteger(0)
    val dormantWakes = new AtomicLong(0L)
    val totalMsgs = new AtomicLong(0L)

    val spawnStartNs = System.nanoTime()

    // 1. Spawn dormant VTs holding stack-exclusive VtAnchor objects.
    val dormantThreads = new Array[Thread](dormantCount)
    var i = 0
    while (i < dormantCount) {
      val id = i
      val t = Thread.startVirtualThread(() => {
        val pay = new Array[Byte](48)
        pay(0) = (id & 0xff).toByte
        pay(47) = ((id >>> 8) & 0xff).toByte
        // Held EXCLUSIVELY on this virtual thread's suspended stack frame!
        val anchor = new VtAnchor(id, expectedMagic(id), 0, pay)
        parkedLatch.countDown()
        while (!stopFlag.get()) {
          LockSupport.park()
          if (!stopFlag.get()) {
            anchor.wakes += 1
            val fresh = new Array[Byte](48)
            fresh(0) = (id & 0xff).toByte
            fresh(47) = ((id >>> 8) & 0xff).toByte
            anchor.payload = fresh
            dormantWakes.incrementAndGet()
          }
        }
        val p = anchor.payload
        if (anchor.id != id ||
            anchor.magic != expectedMagic(id) ||
            p == null ||
            p.length != 48 ||
            p(0) != (id & 0xff).toByte ||
            p(47) != ((id >>> 8) & 0xff).toByte) {
          corruptions.incrementAndGet()
        }
        doneLatch.countDown()
      })
      dormantThreads(i) = t
      i += 1
    }
    parkedLatch.await()

    // 2. Spawn active ping-pong VT pairs.
    val channels = new Array[PairChannel](activePairs)
    var p = 0
    while (p < activePairs) {
      val ch = new PairChannel()
      channels(p) = ch
      val pairId = p

      val tA = Thread.startVirtualThread(() => {
        ch.threadA = Thread.currentThread()
        activeReadyLatch.countDown()
        // Wait for all active pairs to register threadA/threadB before
        // starting ping-pong (avoids scheduler starvation & pre-run msgs).
        startGate.await()
        var seq = 0L
        var localMsgs = 0L
        while (!stopFlag.get()) {
          val pay = new Array[Byte](64)
          pay(0) = (seq & 0xffL).toByte
          pay(63) = (pairId & 0xff).toByte
          ch.slotAtoB.set(new VtMsg(seq, pay))
          val peer = ch.threadB
          if (peer != null) LockSupport.unpark(peer)

          var reply: VtMsg | Null = null
          while ({
            reply = ch.slotBtoA.getAndSet(null);
            reply == null && !stopFlag.get()
          }) {
            LockSupport.parkNanos(500000L)
          }
          if (reply != null) {
            if (reply.seq != seq ||
                reply.payload(0) != (seq & 0xffL).toByte ||
                reply.payload(63) != (pairId & 0xff).toByte) {
              corruptions.incrementAndGet()
            }
            seq += 1L
            localMsgs += 1L
          }
        }
        totalMsgs.addAndGet(localMsgs)
        doneLatch.countDown()
      })

      val tB = Thread.startVirtualThread(() => {
        ch.threadB = Thread.currentThread()
        activeReadyLatch.countDown()
        startGate.await()
        var localMsgs = 0L
        while (!stopFlag.get()) {
          var req: VtMsg | Null = null
          while ({
            req = ch.slotAtoB.getAndSet(null); req == null && !stopFlag.get()
          }) {
            LockSupport.parkNanos(500000L)
          }
          if (req != null) {
            val pay = new Array[Byte](64)
            pay(0) = (req.seq & 0xffL).toByte
            pay(63) = (pairId & 0xff).toByte
            ch.slotBtoA.set(new VtMsg(req.seq, pay))
            val peer = ch.threadA
            if (peer != null) LockSupport.unpark(peer)
            localMsgs += 1L
          }
        }
        totalMsgs.addAndGet(localMsgs)
        doneLatch.countDown()
      })
      val _ = (tA, tB)
      p += 1
    }
    activeReadyLatch.await()
    val spawnMs = (System.nanoTime() - spawnStartNs) / 1e6

    // 3. Release all active ping-pong pairs simultaneously and run timed
    //    measurement with periodic dormant-VT unpark storms (SATB stress).
    val runStartNs = System.nanoTime()
    startGate.countDown()
    val endNs = runStartNs + durationSec.toLong * 1_000_000_000L
    val burstSize =
      if (dormantCount == 0) 0
      else
        Math.max(
          1,
          Math.min(
            512,
            (dormantCount.toLong * unparkBurstPct.toLong / 100L).toInt
          )
        )
    var wakeCursor = 0
    while (System.nanoTime() < endNs) {
      Thread.sleep(50L)
      var k = 0
      while (k < burstSize && dormantCount > 0) {
        LockSupport.unpark(dormantThreads(wakeCursor))
        wakeCursor += 1
        if (wakeCursor >= dormantCount) wakeCursor = 0
        k += 1
      }
    }
    val elapsedMs = (System.nanoTime() - runStartNs) / 1e6

    // 4. Wake every VT cleanly and wait for full stack-anchor verification.
    stopFlag.set(true)
    i = 0
    while (i < dormantCount) {
      LockSupport.unpark(dormantThreads(i))
      i += 1
    }
    p = 0
    while (p < activePairs) {
      val a = channels(p).threadA
      val b = channels(p).threadB
      if (a != null) LockSupport.unpark(a)
      if (b != null) LockSupport.unpark(b)
      p += 1
    }
    doneLatch.await()

    val msgs = totalMsgs.get()
    val wakes = dormantWakes.get()
    val corr = corruptions.get()
    val msgsPerSec =
      if (elapsedMs > 0.0) (msgs.toDouble * 1000.0) / elapsedMs else 0.0
    println(
      s"""RESULT_JSON {"workload":"vt_pingpong","vts":$totalVts,"dormant_vts":$dormantCount,"active_pairs":$activePairs,"spawn_ms":${"%.2f"
          .format(spawnMs)},"elapsed_ms":${"%.2f".format(
          elapsedMs
        )},"total_msgs":$msgs,"msgs_per_sec":${"%.1f".format(
          msgsPerSec
        )},"dormant_wakes":$wakes,"corruptions":$corr}"""
    )
    if (corr != 0 || msgs <= 0L) {
      System.err.println(
        s"ERROR: vt integrity failure corruptions=$corr totalMsgs=$msgs"
      )
      System.exit(2)
    }
  }
}

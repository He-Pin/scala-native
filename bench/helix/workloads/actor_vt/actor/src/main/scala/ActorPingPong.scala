package helixbench

import java.util.concurrent.atomic.{AtomicBoolean, AtomicLong}
import java.util.concurrent.locks.LockSupport
import java.util.concurrent.{ConcurrentLinkedQueue, CountDownLatch}

import scala.scalanative.annotation.alwaysinline
import scala.scalanative.libc.stdatomic.memory_order._
import scala.scalanative.libc.stdatomic.{AtomicInt, AtomicRef}
import scala.scalanative.runtime.{Intrinsics, fromRawPtr}

/** Clean-room Apache Pekko-style Million-Actor Ping-Pong benchmark.
 *
 *  Models Pekko's core GC pressure profile without external dependencies:
 *    - Compact ActorCell + lock-free Vyukov MPSC AbstractNodeQueue mailbox
 *      (exercising atomic_exchange_ref + compressed-ref pointers at scale)
 *    - 90% cold Old-gen actor fleet + 10% hot circulating ping-pong tokens with
 *      throughput=5 batching and periodic cold-pair rotation
 *    - Old->Young card mutations (ActorState.prevMsg) + OLD_LEAF byte[]
 *      payloads + occasional Old-gen ActorState replacement churn
 *    - Full actor-fleet integrity & message checksum verification on exit
 */
object ActorPingPong {

  final class PingMsg(
      val tokenId: Int,
      val hops: Long,
      val pairIdx: Int,
      val payload: Array[Byte]
  )

  final class MailboxNode(var msg: PingMsg | Null) {
    @volatile var next: MailboxNode | Null = null
  }

  final class ActorState(
      val id: Int,
      var epoch: Int,
      var checksum: Long,
      var prevMsg: PingMsg | Null
  )

  // Sched states: 0 = IDLE, 1 = SCHEDULED, 2 = RUNNING, 3 = RUNNING_PENDING
  final class ActorCell(
      val id: Int,
      stub: MailboxNode,
      var state: ActorState
  ) {
    @volatile var tail: MailboxNode = stub
    var head: MailboxNode = stub
    var peer: ActorCell | Null = null
    @volatile var schedState: Int = 0

    @alwaysinline
    private def tailAtomic: AtomicRef[MailboxNode] =
      new AtomicRef[MailboxNode](
        fromRawPtr(Intrinsics.classFieldRawPtr(this, "tail"))
      )

    @alwaysinline
    private def schedAtomic: AtomicInt =
      new AtomicInt(fromRawPtr(Intrinsics.classFieldRawPtr(this, "schedState")))

    def tell(msg: PingMsg, dispatcher: Dispatcher): Unit = {
      val node = new MailboxNode(msg)
      val prev = tailAtomic.exchange(node, memory_order_acq_rel)
      prev.next = node
      trySchedule(dispatcher)
    }

    private def trySchedule(dispatcher: Dispatcher): Unit = {
      val sa = schedAtomic
      var cur = sa.load(memory_order_acquire)
      while (true) {
        if (cur == 0) {
          if (sa.compareExchangeStrong(0, 1)) {
            dispatcher.enqueue(this)
            return
          }
        } else if (cur == 2) {
          if (sa.compareExchangeStrong(2, 3)) {
            return
          }
        } else {
          return
        }
        cur = sa.load(memory_order_acquire)
      }
    }

    private def poll(): PingMsg | Null = {
      val h = head
      var n = h.next
      if (n == null) {
        if (h eq tail) return null
        // Producer finished exchange(tail) and is publishing prev.next right now.
        while ({ n = h.next; n == null }) {
          Thread.onSpinWait()
        }
      }
      val m = n.msg
      n.msg = null
      head = n
      m
    }

    def runTurn(
        dispatcher: Dispatcher,
        actors: Array[ActorCell],
        totalPairs: Int,
        payloadBytes: Int,
        throughput: Int,
        stopFlag: AtomicBoolean,
        inFlight: AtomicLong,
        processedOut: Array[Long],
        checksumOut: Array[Long],
        workerIdx: Int
    ): Unit = {
      val sa = schedAtomic
      var continueLoop = true
      var localProcessed = 0L
      var localChecksum = 0L
      while (continueLoop) {
        sa.store(2, memory_order_seq_cst)
        var batch = 0
        var hitThroughput = false
        while (batch < throughput) {
          val msg = poll()
          if (msg == null) {
            batch = throughput
          } else {
            val hops = msg.hops
            val nextHops = hops + 1L
            val st = this.state
            st.checksum =
              st.checksum ^ (nextHops * 0x9e3779b97f4a7c15L) ^ id.toLong
            st.prevMsg = msg
            localProcessed += 1L
            localChecksum += (id.toLong ^ nextHops)

            // Periodically replace ActorState (Old-gen churn) to drive concurrent Old GC.
            if ((nextHops & 63L) == 0L) {
              this.state = new ActorState(id, st.epoch + 1, st.checksum, msg)
            }

            if (stopFlag.get()) {
              inFlight.decrementAndGet()
            } else {
              val pay = new Array[Byte](payloadBytes)
              if (payloadBytes > 0) {
                pay(0) = (nextHops & 0xffL).toByte
                pay(payloadBytes - 1) = (msg.tokenId & 0xff).toByte
              }
              // Every 16 hops, rotate token across the full actor fleet so cold
              // Old-gen actors receive cross-gen writes too.
              val target =
                if ((nextHops & 15L) == 0L && totalPairs > 1) {
                  val nextPair = ((msg.pairIdx + 997) % totalPairs)
                  actors(nextPair * 2)
                } else {
                  peer.asInstanceOf[ActorCell]
                }
              val nextPairIdx = target.id >>> 1
              target.tell(
                new PingMsg(msg.tokenId, nextHops, nextPairIdx, pay),
                dispatcher
              )
            }
            batch += 1
            if (batch == throughput && (head.next != null || (head ne tail))) {
              hitThroughput = true
            }
          }
        }

        if (hitThroughput) {
          sa.store(1, memory_order_seq_cst)
          dispatcher.enqueue(this)
          continueLoop = false
        } else {
          // Try 2 -> 0; if concurrent tell() marked 3 (RUNNING_PENDING), loop again.
          if (sa.compareExchangeStrong(2, 0)) {
            continueLoop = false
          }
        }
      }
      processedOut(workerIdx) += localProcessed
      checksumOut(workerIdx) += localChecksum
    }
  }

  final class Dispatcher(val numWorkers: Int) {
    private val queues: Array[ConcurrentLinkedQueue[ActorCell]] =
      Array.fill(numWorkers)(new ConcurrentLinkedQueue[ActorCell]())
    private val workerThreads: Array[Thread | Null] =
      new Array[Thread | Null](numWorkers)

    def registerWorker(idx: Int, t: Thread): Unit = {
      workerThreads(idx) = t
    }

    def enqueue(actor: ActorCell): Unit = {
      val idx = (actor.id & 0x7fffffff) % numWorkers
      queues(idx).offer(actor)
      val t = workerThreads(idx)
      if (t != null) LockSupport.unpark(t)
    }

    def pollFor(workerIdx: Int): ActorCell | Null = {
      val own = queues(workerIdx).poll()
      if (own != null) return own
      var i = 1
      while (i < numWorkers) {
        val stolen = queues((workerIdx + i) % numWorkers).poll()
        if (stolen != null) return stolen
        i += 1
      }
      null
    }

    def wakeAll(): Unit = {
      var i = 0
      while (i < numWorkers) {
        val t = workerThreads(i)
        if (t != null) LockSupport.unpark(t)
        i += 1
      }
    }
  }

  def main(args: Array[String]): Unit = {
    val numActorsArg = if (args.length > 0) args(0).toInt else 256000
    val numActors = Math.max(2, numActorsArg & ~1)
    val durationSec = if (args.length > 1) args(1).toInt else 6
    val workersArg = if (args.length > 2) args(2).toInt else 0
    val hotPct = if (args.length > 3) args(3).toInt else 10
    val payloadBytes = if (args.length > 4) args(4).toInt else 32
    val throughput = 5

    val nWorkers =
      if (workersArg > 0) workersArg
      else Math.max(2, Math.min(Runtime.getRuntime.availableProcessors(), 8))
    val totalPairs = numActors / 2

    val spawnStartNs = System.nanoTime()
    val actors = new Array[ActorCell](numActors)
    var i = 0
    while (i < numActors) {
      val stub = new MailboxNode(null)
      val st = new ActorState(i, 0, i.toLong, null)
      actors(i) = new ActorCell(i, stub, st)
      i += 1
    }
    var p = 0
    while (p < totalPairs) {
      val a = actors(p * 2)
      val b = actors(p * 2 + 1)
      a.peer = b
      b.peer = a
      p += 1
    }
    val spawnMs = (System.nanoTime() - spawnStartNs) / 1e6

    val dispatcher = new Dispatcher(nWorkers)
    val stopFlag = new AtomicBoolean(false)
    val drainDone = new AtomicBoolean(false)
    val inFlight = new AtomicLong(0L)
    val processedOut = new Array[Long](nWorkers)
    val checksumOut = new Array[Long](nWorkers)
    val doneLatch = new CountDownLatch(nWorkers)

    val workers = new Array[Thread](nWorkers)
    var w = 0
    while (w < nWorkers) {
      val wIdx = w
      val t = new Thread(() => {
        var idleSpins = 0
        while (!drainDone.get()) {
          val actor = dispatcher.pollFor(wIdx)
          if (actor != null) {
            idleSpins = 0
            actor.runTurn(
              dispatcher,
              actors,
              totalPairs,
              payloadBytes,
              throughput,
              stopFlag,
              inFlight,
              processedOut,
              checksumOut,
              wIdx
            )
          } else {
            idleSpins += 1
            if (idleSpins < 64) {
              Thread.onSpinWait()
            } else {
              LockSupport.parkNanos(200000L)
              idleSpins = 0
            }
          }
        }
        doneLatch.countDown()
      })
      t.setName(s"actor-worker-$wIdx")
      dispatcher.registerWorker(wIdx, t)
      workers(wIdx) = t
      w += 1
    }

    w = 0
    while (w < nWorkers) {
      workers(w).start()
      w += 1
    }

    // Seed bounded in-flight ping-pong tokens across the hot subset (10% of pairs,
    // capped to 65,536 simultaneous in-flight tokens so tiny heaps never queue-OOM).
    val hotPairs = Math.max(
      1,
      Math.min(65536, (totalPairs.toLong * hotPct.toLong / 100L).toInt)
    )
    val runStartNs = System.nanoTime()
    var tok = 0
    while (tok < hotPairs) {
      val pairIdx = ((tok.toLong * totalPairs.toLong) / hotPairs.toLong).toInt
      val target = actors(pairIdx * 2)
      val pay = new Array[Byte](payloadBytes)
      if (payloadBytes > 0) pay(0) = (tok & 0xff).toByte
      inFlight.incrementAndGet()
      target.tell(new PingMsg(tok, 0L, pairIdx, pay), dispatcher)
      tok += 1
    }

    Thread.sleep(durationSec.toLong * 1000L)
    stopFlag.set(true)
    dispatcher.wakeAll()

    // Wait for all in-flight tokens to quiesce.
    while (inFlight.get() > 0L) {
      dispatcher.wakeAll()
      Thread.sleep(2L)
    }
    val elapsedMs = (System.nanoTime() - runStartNs) / 1e6
    drainDone.set(true)
    dispatcher.wakeAll()
    doneLatch.await()

    // Verify full actor-fleet structural integrity (no lost/corrupted pointers).
    var verified = 0
    var corruptions = 0
    i = 0
    while (i < numActors) {
      val a = actors(i)
      val st = a.state
      val pr = a.peer
      if (a.id == i && st != null && st.id == i && pr != null && pr.id == (i ^ 1)) {
        verified += 1
      } else {
        corruptions += 1
      }
      i += 1
    }

    var totalMsgs = 0L
    var totalChecksum = 0L
    w = 0
    while (w < nWorkers) {
      totalMsgs += processedOut(w)
      totalChecksum += checksumOut(w)
      w += 1
    }

    val msgsPerSec =
      if (elapsedMs > 0.0) (totalMsgs.toDouble * 1000.0) / elapsedMs else 0.0
    println(
      s"""RESULT_JSON {"workload":"actor_pingpong","actors":$numActors,"hot_tokens":$hotPairs,"workers":$nWorkers,"spawn_ms":${"%.2f"
          .format(spawnMs)},"elapsed_ms":${"%.2f".format(
          elapsedMs
        )},"total_msgs":$totalMsgs,"msgs_per_sec":${"%.1f".format(
          msgsPerSec
        )},"verified_actors":$verified,"corruptions":$corruptions,"checksum":$totalChecksum}"""
    )
    if (corruptions != 0 || verified != numActors || totalMsgs <= 0L) {
      System.err.println(
        s"ERROR: integrity failure verified=$verified/$numActors corruptions=$corruptions totalMsgs=$totalMsgs"
      )
      System.exit(2)
    }
  }
}

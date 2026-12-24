package helixbench

import java.util.Arrays
import java.util.concurrent.atomic.{AtomicBoolean, AtomicLong, AtomicReference}

/** Realistic Real-Time Game-Engine Frame-Loop Workload (Pillar #7).
 *
 *  Models both:
 *    1. Single-core 50 FPS Playdate-class handheld loops (`16M`, `bgThreads=0`,
 *       `20.0 ms` frame budget, 1-bit framebuffer + tilemap + sprite/entity
 *       churn), and
 *    2. Multi-core 60/120 FPS Scala functional/ECS game loops (`32M..1G`,
 *       `16.67 ms` / `8.33 ms` frame budget, `scala-game-library`-style
 *       immutable `Vec2`/`Transform`/`DrawCmd` allocations, boss particle-wave
 *       survival bursts, periodic level-transition `OLD_LEAF` + spatial-grid
 *       asset swaps, brief menu idle-to-action wakeup, and background audio/
 *       asset streaming threads).
 *
 *  Measures actual per-frame work+GC latency (`P50`, `P99`, `P99.9`, `Max`),
 *  `1% Low FPS`, `0.1% Low FPS`, `Dropped Frames`, post-menu `Wakeup Frame`,
 *  and strict checksum integrity (`corruptions == 0`).
 *
 *  Usage: GameLoopBench <targetFps> <liveMB> <frameAllocKB> <levelMB>
 *  <bgThreads> <frames> [hintMode]
 */
object GameLoopBench {

  // Immutable functional math / render-queue records (scala-game-library style)
  final class Vec2(val x: Float, val y: Float) {
    def add(o: Vec2): Vec2 = new Vec2(x + o.x, y + o.y)
    def scale(s: Float): Vec2 = new Vec2(x * s, y * s)
  }

  final class Transform(
      val pos: Vec2,
      val vel: Vec2,
      val rot: Float,
      val layer: Int
  )

  final class DrawCmd(
      val entityId: Int,
      val transform: Transform,
      val spriteId: Int,
      val tint: Int
  )

  // Medium-lived ECS entity / bullet / particle surviving 5..90 frames
  final class Entity(
      val id: Int,
      var transform: Transform,
      var hp: Int,
      var ttl: Int,
      var tag: String
  )

  // Level/scene asset chunk: OLD_LEAF binary textures/audio/tilemaps +
  // pointer-bearing spatial hash grid linking active entities.
  final class LevelChunk(
      val levelId: Int,
      val tiles: Array[Byte],
      val audioPcm: Array[Float],
      val spatialGrid: Array[AnyRef]
  ) {
    def verifyChecksum(): Boolean = {
      val b0 = (levelId & 0xff).toByte
      val b1 = ((levelId * 31 + 17) & 0xff).toByte
      val f0 = (levelId & 255).toFloat * 0.25f
      tiles.length >= 2 &&
        tiles(0) == b0 &&
        tiles(tiles.length - 1) == b1 &&
        audioPcm.length >= 2 &&
        audioPcm(0) == f0 &&
        audioPcm(audioPcm.length - 1) == f0 + 1.0f
    }
  }

  private def nextXorShift(x0: Long): Long = {
    var x = x0
    x ^= x << 13
    x ^= x >>> 7
    x ^= x << 17
    x
  }

  private def buildLevelChunk(
      levelId: Int,
      chunkBytes: Int,
      entities: Array[Entity]
  ): LevelChunk = {
    val tileBytes = math.max(4096, (chunkBytes.toLong * 60L / 100L).toInt)
    val pcmFloats =
      math.max(1024, ((chunkBytes.toLong * 35L / 100L) / 4L).toInt)
    val gridSlots = math.max(128, math.min(4096, entities.length / 2))

    val tiles = new Array[Byte](tileBytes)
    val b0 = (levelId & 0xff).toByte
    val b1 = ((levelId * 31 + 17) & 0xff).toByte
    tiles(0) = b0
    tiles(tileBytes - 1) = b1
    // Sparse page touch simulating tilemap/texture upload without memset-only noise
    var i = 4096
    while (i < tileBytes - 1) {
      tiles(i) = ((levelId + i) & 0xff).toByte
      i += 16384
    }

    val pcm = new Array[Float](pcmFloats)
    val f0 = (levelId & 255).toFloat * 0.25f
    pcm(0) = f0
    pcm(pcmFloats - 1) = f0 + 1.0f
    var j = 1024
    while (j < pcmFloats - 1) {
      pcm(j) = f0 + 0.5f
      j += 4096
    }

    val grid = new Array[AnyRef](gridSlots)
    var k = 0
    val nEnt = entities.length
    while (k < gridSlots) {
      if (nEnt > 0) {
        grid(k) = entities((k * 7 + levelId) % nEnt)
      }
      k += 1
    }

    new LevelChunk(levelId, tiles, pcm, grid)
  }

  def main(args: Array[String]): Unit = {
    val targetFps = if (args.length >= 1) args(0).toInt else 120
    val liveMB = if (args.length >= 2) args(1).toInt else 28
    val frameAllocKB = if (args.length >= 3) args(2).toInt else 256
    val levelMB = if (args.length >= 4) args(3).toInt else 10
    val bgThreads = if (args.length >= 5) args(4).toInt else 1
    val totalFrames = if (args.length >= 6) args(5).toInt else 600
    val useFrameHint = if (args.length >= 7) args(6).toInt != 0 else false
    val warmupFrames = math.min(60, math.max(20, totalFrames / 6))

    require(targetFps > 0 && targetFps <= 480, s"Invalid targetFps=$targetFps")
    require(liveMB >= 2, s"Invalid liveMB=$liveMB")
    require(frameAllocKB >= 8, s"Invalid frameAllocKB=$frameAllocKB")
    require(levelMB >= 1, s"Invalid levelMB=$levelMB")
    require(bgThreads >= 0 && bgThreads <= 8, s"Invalid bgThreads=$bgThreads")
    require(totalFrames >= 60, s"Invalid totalFrames=$totalFrames")

    val budgetNs: Long = 1000000000L / targetFps.toLong
    val budgetMs: Double = 1000.0 / targetFps.toDouble

    // Split live resident set: ~70% asset chunks (OLD_LEAF + spatial grids),
    // ~30% persistent ECS entity world + string tags.
    val assetTargetBytes = (liveMB.toLong * 1024L * 1024L * 70L) / 100L
    val levelBytes = levelMB.toLong * 1024L * 1024L
    // Use 4..12 resident chunks sized cleanly across both ordinary & 4x Medium
    // Super-Region regimes.
    val chunkCount = math.max(
      4,
      math.min(
        16,
        math.max(
          4,
          (assetTargetBytes / math.max(65536L, levelBytes / 4L)).toInt
        )
      )
    )
    val chunkBytes =
      math.max(32768, (assetTargetBytes / chunkCount.toLong).toInt)

    val entityTargetBytes = (liveMB.toLong * 1024L * 1024L * 30L) / 100L
    val approxEntityBytes = 128L
    val entityCount = math.max(
      1024,
      math.min(600000, (entityTargetBytes / approxEntityBytes).toInt)
    )

    val tags = Array.tabulate(64)(i => s"ent_archetype_$i")
    val entities = new Array[Entity](entityCount)
    var rng = 0x9e3779b97f4a7c15L
    var idx = 0
    while (idx < entityCount) {
      rng = nextXorShift(rng)
      val x = ((rng & 0xfffL).toFloat) * 0.25f
      val y = (((rng >>> 12) & 0xfffL).toFloat) * 0.25f
      val tr =
        new Transform(new Vec2(x, y), new Vec2(0.5f, -0.25f), 0.1f, idx & 7)
      entities(idx) = new Entity(idx, tr, 100, 15 + (idx & 63), tags(idx & 63))
      idx += 1
    }

    val chunks = new Array[LevelChunk](chunkCount)
    var c = 0
    while (c < chunkCount) {
      chunks(c) = buildLevelChunk(c + 1, chunkBytes, entities)
      c += 1
    }

    // Playdate-style 1-bit framebuffer / double-buffer scratch (400x240 / 8 = 12 KiB
    // on 16M; scaled up to 128 KiB command/tile scratch on desktop).
    val fbBytes =
      if (liveMB <= 8) 12000 else math.min(131072, frameAllocKB * 256)
    var framebuffer = new Array[Byte](fbBytes)

    // Ephemeral objects per frame (~128 B per DrawCmd + Transform + 2 Vec2).
    val baseCmdsPerFrame =
      math.max(64, (frameAllocKB.toLong * 1024L / 128L).toInt)
    // Short-lived particle ring surviving 8..16 frames (crosses Young GCs).
    val particleRingLen = math.max(256, math.min(32768, baseCmdsPerFrame * 2))
    val particleRing = new Array[Entity](particleRingLen)
    var particleCursor = 0

    val bgStop = new AtomicBoolean(false)
    val bgError = new AtomicReference[Throwable](null)
    val bgMixedPackets = new AtomicLong(0L)
    val bgWorkers = new Array[Thread](bgThreads)

    // Background audio-mixer / asset-streaming threads (for multi-core tiers).
    var t = 0
    while (t < bgThreads) {
      val tid = t
      val th = new Thread(new Runnable {
        override def run(): Unit = {
          try {
            var localRng =
              0x517cc1b727220a95L ^ (tid.toLong * 0x9e3779b97f4a7c15L)
            val audioSamples = math.max(256, math.min(4096, frameAllocKB * 4))
            val recentAudio = new Array[Array[Float]](8)
            var slot = 0
            while (!bgStop.get()) {
              localRng = nextXorShift(localRng)
              val mix = new Array[Float](audioSamples)
              val amp = ((localRng & 255L).toFloat) * 0.001f
              mix(0) = amp
              mix(audioSamples - 1) = -amp
              recentAudio(slot & 7) = mix
              slot += 1
              // Occasional small decoded sprite-meta allocation
              val cmd = new DrawCmd(
                slot,
                new Transform(new Vec2(amp, -amp), new Vec2(1f, 0f), 0f, tid),
                slot & 255,
                slot
              )
              if (cmd.entityId < 0) bgMixedPackets.addAndGet(-1L)
              bgMixedPackets.incrementAndGet()
              // Pace at ~2 ms audio buffer cadence (realistic 48 kHz / 96-sample audio callback)
              Thread.sleep(2L)
            }
          } catch {
            case ex: Throwable => bgError.compareAndSet(null, ex)
          }
        }
      })
      th.setDaemon(true)
      th.setName(s"game-audio-bg-$tid")
      th.start()
      bgWorkers(t) = th
      t += 1
    }

    val measuredFrameNs = new Array[Long](totalFrames)
    val measuredFrameFlags =
      new Array[Int](totalFrames) // bit0=burst, bit1=levelSwap, bit2=wakeup
    var corruptions = 0L
    var checksumSink = 0L
    var nextLevelId = chunkCount + 1
    var wakeupFrameMs = 0.0
    var entityCursor = 0
    val pauseAtMeasuredFrame = totalFrames / 3

    def runSingleFrame(
        frameIdx: Int,
        isBossBurst: Boolean,
        isLevelSwap: Boolean
    ): Unit = {
      // 1. Update active slice of ECS entities (mutating Transform refs ->
      //    cross-gen Old->Young card marks).
      val updates = math.min(entityCount, math.max(128, baseCmdsPerFrame / 2))
      var u = 0
      while (u < updates) {
        val e = entities(entityCursor)
        val oldTr = e.transform
        val nextPos = oldTr.pos.add(oldTr.vel)
        e.transform =
          new Transform(nextPos, oldTr.vel, oldTr.rot + 0.016f, oldTr.layer)
        e.ttl -= 1
        if (e.ttl <= 0) {
          // Respawn entity with fresh instance (tests tenuring / Young churn)
          entities(entityCursor) = new Entity(
            e.id,
            e.transform,
            100,
            20 + ((frameIdx + u) & 63),
            tags((frameIdx + u) & 63)
          )
        }
        entityCursor += 1
        if (entityCursor >= entityCount) entityCursor = 0
        u += 1
      }

      // 2. Boss / explosion particle wave burst (every 45 frames for 6 frames):
      //    triples survival pressure across Young GCs!
      val burstMult = if (isBossBurst) 3 else 1
      val spawnParticles = math.max(32, (baseCmdsPerFrame / 4) * burstMult)
      var p = 0
      while (p < spawnParticles) {
        val tr = new Transform(
          new Vec2(p.toFloat * 0.1f, frameIdx.toFloat * 0.05f),
          new Vec2(1.2f, -0.8f),
          0.25f,
          3
        )
        particleRing(particleCursor) = new Entity(p, tr, 10, 12, tags(p & 63))
        particleCursor += 1
        if (particleCursor >= particleRingLen) particleCursor = 0
        p += 1
      }

      // 3. Build immutable per-frame render command list (scala-game-library
      //    functional style — 100% ephemeral Young garbage).
      val cmdCount = baseCmdsPerFrame
      val cmds = new Array[DrawCmd](cmdCount)
      var i = 0
      while (i < cmdCount) {
        val e = entities((entityCursor + i * 13) % entityCount)
        val tr = e.transform
        val screenPos = tr.pos.scale(1.01f)
        val drawTr = new Transform(screenPos, tr.vel, tr.rot, tr.layer)
        cmds(i) = new DrawCmd(e.id, drawTr, i & 511, (frameIdx ^ i) & 0xffffff)
        i += 1
      }
      // Consume draw commands into framebuffer / checksum
      val sampleCmd = cmds(frameIdx % cmdCount)
      checksumSink += sampleCmd.entityId.toLong + sampleCmd.tint.toLong
      framebuffer(frameIdx % fbBytes) = (sampleCmd.tint & 0xff).toByte
      if ((frameIdx & 15) == 0) {
        // Periodic double-buffer / offscreen target reallocation
        val nextFb = new Array[Byte](fbBytes)
        nextFb(0) = framebuffer(0)
        nextFb(fbBytes - 1) = (frameIdx & 0xff).toByte
        framebuffer = nextFb
      }

      // 4. Periodic level / scene asset streaming swap (every 120 frames):
      //    replaces ~levelMB of OLD_LEAF + spatial-grid chunks, creating
      //    controlled Old-generation turnover & promotion surges.
      if (isLevelSwap) {
        val chunksToSwap = math.max(
          1,
          math.min(
            chunkCount / 2,
            (levelBytes / math.max(1L, chunkBytes.toLong)).toInt
          )
        )
        var s = 0
        while (s < chunksToSwap) {
          val slot = (nextLevelId + s) % chunkCount
          val prev = chunks(slot)
          if (prev == null || !prev.verifyChecksum()) {
            corruptions += 1L
          }
          chunks(slot) = buildLevelChunk(nextLevelId, chunkBytes, entities)
          nextLevelId += 1
          s += 1
        }
      } else if ((frameIdx & 7) == 0) {
        val chk = chunks(frameIdx % chunkCount)
        if (chk == null || !chk.verifyChecksum()) {
          corruptions += 1L
        }
      }
    }

    // Warmup frames (excluded from latency percentiles so JIT/TLAB/page-fault
    // cold init does not skew steady-state FPS telemetry).
    var wf = 0
    while (wf < warmupFrames) {
      runSingleFrame(
        wf,
        isBossBurst = false,
        isLevelSwap = (wf == warmupFrames - 1)
      )
      wf += 1
    }

    val benchStartNs = System.nanoTime()
    var f = 0
    while (f < totalFrames) {
      // Simulate brief menu/idle pause (120 ms) before instant action resume
      // to catch Eco-mode wakeup stutter on frame 1 after idle.
      if (f == pauseAtMeasuredFrame) {
        Thread.sleep(120L)
      }

      val isBossBurst = ((f % 45) >= 39)
      val isLevelSwap = (f > 0 && (f % 120) == 0)

      val t0 = System.nanoTime()
      runSingleFrame(
        f + warmupFrames,
        isBossBurst = isBossBurst,
        isLevelSwap = isLevelSwap
      )
      val t1 = System.nanoTime()

      var frameNs = t1 - t0
      if (useFrameHint) {
        // Call advisory end-of-frame VSync-slack hint after render() finishes.
        // Anti-cheat: if frameHint ever pushes total frame time past budgetNs,
        // charge the full overrun directly to frameNs!
        val rawSlackUs = (budgetNs - frameNs) / 1000L
        val hintUs = if (rawSlackUs > 500L) rawSlackUs - 500L else 0L
        scala.scalanative.runtime.GC.frameHint(hintUs)
        val tAfterHint = System.nanoTime()
        val totalFrameNs = tAfterHint - t0
        if (totalFrameNs > budgetNs) {
          frameNs = totalFrameNs
        }
        val remSlackNs = budgetNs - totalFrameNs
        if (remSlackNs > 1500000L) {
          val sleepMs = (remSlackNs - 500000L) / 1000000L
          if (sleepMs > 0L) {
            Thread.sleep(sleepMs)
          }
        }
      } else {
        // Pace to target VSync cadence (sleep remaining slack if within budget)
        val slackNs = budgetNs - frameNs
        if (slackNs > 1500000L) {
          val sleepMs = (slackNs - 500000L) / 1000000L
          if (sleepMs > 0L) {
            Thread.sleep(sleepMs)
          }
        }
      }

      measuredFrameNs(f) = frameNs
      var fl = 0
      if (isBossBurst) fl |= 1
      if (isLevelSwap) fl |= 2
      if (f == pauseAtMeasuredFrame) {
        fl |= 4
        wakeupFrameMs = frameNs.toDouble / 1e6
      }
      measuredFrameFlags(f) = fl
      f += 1
    }
    val benchElapsedSec = (System.nanoTime() - benchStartNs).toDouble / 1e9

    bgStop.set(true)
    t = 0
    while (t < bgThreads) {
      bgWorkers(t).join(3000L)
      t += 1
    }
    val err = bgError.get()
    if (err != null) {
      throw new RuntimeException("Background audio/asset worker failed", err)
    }

    // Final full integrity sweep of all resident chunks
    c = 0
    while (c < chunkCount) {
      if (chunks(c) == null || !chunks(c).verifyChecksum()) {
        corruptions += 1L
      }
      c += 1
    }

    // Compute exact frame latency distribution & 1% Low / 0.1% Low FPS
    val sorted = measuredFrameNs.clone()
    Arrays.sort(sorted)
    val n = sorted.length
    def pctMs(p: Double): Double = {
      val i = math.min(n - 1, math.max(0, math.ceil(n * p).toInt - 1))
      sorted(i).toDouble / 1e6
    }

    var sumFrameNs = 0L
    var dropped = 0
    var k = 0
    while (k < n) {
      val ns = sorted(k)
      sumFrameNs += ns
      if (ns > budgetNs) dropped += 1
      k += 1
    }

    def lowPctFps(frac: Double): Double = {
      val tailCount = math.max(1, math.ceil(n * frac).toInt)
      var tailSumNs = 0L
      var j = n - tailCount
      while (j < n) {
        // Effective frame period is max(budgetNs, frameWorkNs) under VSync
        val effNs = if (sorted(j) > budgetNs) sorted(j) else budgetNs
        tailSumNs += effNs
        j += 1
      }
      val avgTailMs = (tailSumNs.toDouble / tailCount.toDouble) / 1e6
      if (avgTailMs > 0.0) 1000.0 / avgTailMs else 0.0
    }

    // Also compute raw uncapped compute-only 1% Low / 0.1% Low FPS (sensitive
    // even when every frame beats VSync budget).
    val p50Ms = pctMs(0.50)
    val p95Ms = pctMs(0.95)
    val p99Ms = pctMs(0.99)
    val p999Ms = pctMs(0.999)
    val maxMs = sorted(n - 1).toDouble / 1e6
    val meanMs = (sumFrameNs.toDouble / n.toDouble) / 1e6
    val low1Fps = lowPctFps(0.01)
    val low01Fps = lowPctFps(0.001)
    val droppedPct = (dropped.toDouble * 100.0) / n.toDouble
    val avgVsyncFps = {
      var effSumNs = 0L
      var j = 0
      while (j < n) {
        effSumNs += (if (sorted(j) > budgetNs) sorted(j) else budgetNs)
        j += 1
      }
      1000.0 / ((effSumNs.toDouble / n.toDouble) / 1e6)
    }

    // Track top 5 slowest frames with (frame, ms, flags) for instant forensics
    val topIdx = new Array[Int](math.min(5, n))
    var ti = 0
    while (ti < topIdx.length) {
      topIdx(ti) = -1
      ti += 1
    }
    var fi = 0
    while (fi < n) {
      val ns = measuredFrameNs(fi)
      var pos = topIdx.length - 1
      if (topIdx(pos) < 0 || ns > measuredFrameNs(topIdx(pos))) {
        while (pos > 0 && (topIdx(pos - 1) < 0 || ns > measuredFrameNs(
              topIdx(pos - 1)
            ))) {
          topIdx(pos) = topIdx(pos - 1)
          pos -= 1
        }
        topIdx(pos) = fi
      }
      fi += 1
    }
    val slowJson = new StringBuilder("[")
    ti = 0
    while (ti < topIdx.length) {
      val idxF = topIdx(ti)
      if (idxF >= 0) {
        if (ti > 0) slowJson.append(',')
        val fl = measuredFrameFlags(idxF)
        val ms = measuredFrameNs(idxF).toDouble / 1e6
        slowJson.append(
          s"""{"f":$idxF,"ms":${f"$ms%.2f"},"burst":${(fl & 1) != 0},"swap":${(fl & 2) != 0},"wake":${(fl & 4) != 0}}"""
        )
      }
      ti += 1
    }
    slowJson.append(']')

    println(
      s"""RESULT_JSON {"target_fps":$targetFps,"budget_ms":${f"$budgetMs%.3f"},"frames":$n,"live_mb":$liveMB,"frame_alloc_kb":$frameAllocKB,"level_mb":$levelMB,"bg_threads":$bgThreads,"elapsed_sec":${f"$benchElapsedSec%.3f"},"frame_mean_ms":${f"$meanMs%.3f"},"frame_p50_ms":${f"$p50Ms%.3f"},"frame_p95_ms":${f"$p95Ms%.3f"},"frame_p99_ms":${f"$p99Ms%.3f"},"frame_p999_ms":${f"$p999Ms%.3f"},"frame_max_ms":${f"$maxMs%.3f"},"wakeup_frame_ms":${f"$wakeupFrameMs%.3f"},"avg_fps":${f"$avgVsyncFps%.2f"},"low_1pct_fps":${f"$low1Fps%.2f"},"low_01pct_fps":${f"$low01Fps%.2f"},"dropped_frames":$dropped,"dropped_pct":${f"$droppedPct%.2f"},"bg_packets":${bgMixedPackets
          .get()},"corruptions":$corruptions,"checksum":$checksumSink,"slow_frames":${slowJson.toString}}"""
    )
    if (corruptions != 0L) {
      System.err.println(
        s"FATAL: detected $corruptions game-asset corruptions!"
      )
      System.exit(2)
    }
  }
}

import scala.scalanative.build.{GC, LTO, Mode}

val commonSettings = Seq(
  scalaVersion := "3.3.9",
  scalacOptions ++= Seq("-deprecation")
)

def nativeSettings(gcImpl: GC) = Seq(
  Compile / nativeConfig ~= (_.withGC(gcImpl)
    .withMode(Mode.releaseFast)
    .withLTO(LTO.none)
    .withMultithreading(true)
    .withGarbageCollectorConfig(_.withStatsEnabled(true)))
)

lazy val gameLoopHelix = project
  .in(file("gameLoopHelix"))
  .enablePlugins(ScalaNativePlugin)
  .settings(commonSettings)
  .settings(nativeSettings(GC("helix")))
  .settings(
    Compile / unmanagedSourceDirectories += (LocalRootProject / baseDirectory).value / "src/main/scala",
    Compile / mainClass := Some("helixbench.GameLoopBench")
  )

lazy val gameLoopCommix = project
  .in(file("gameLoopCommix"))
  .enablePlugins(ScalaNativePlugin)
  .settings(commonSettings)
  .settings(nativeSettings(GC.commix))
  .settings(
    Compile / unmanagedSourceDirectories += (LocalRootProject / baseDirectory).value / "src/main/scala",
    Compile / mainClass := Some("helixbench.GameLoopBench")
  )

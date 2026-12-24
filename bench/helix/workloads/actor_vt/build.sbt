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

lazy val actorHelix = project
  .in(file("actorHelix"))
  .enablePlugins(ScalaNativePlugin)
  .settings(commonSettings)
  .settings(nativeSettings(GC("helix")))
  .settings(
    Compile / unmanagedSourceDirectories += (LocalRootProject / baseDirectory).value / "actor/src/main/scala",
    Compile / mainClass := Some("helixbench.ActorPingPong")
  )

lazy val actorCommix = project
  .in(file("actorCommix"))
  .enablePlugins(ScalaNativePlugin)
  .settings(commonSettings)
  .settings(nativeSettings(GC.commix))
  .settings(
    Compile / unmanagedSourceDirectories += (LocalRootProject / baseDirectory).value / "actor/src/main/scala",
    Compile / mainClass := Some("helixbench.ActorPingPong")
  )

lazy val vtHelix = project
  .in(file("vtHelix"))
  .enablePlugins(ScalaNativePlugin)
  .settings(commonSettings)
  .settings(nativeSettings(GC("helix")))
  .settings(
    Compile / unmanagedSourceDirectories += (LocalRootProject / baseDirectory).value / "vt/src/main/scala",
    Compile / mainClass := Some("helixbench.VtPingPong")
  )

lazy val vtCommix = project
  .in(file("vtCommix"))
  .enablePlugins(ScalaNativePlugin)
  .settings(commonSettings)
  .settings(nativeSettings(GC.commix))
  .settings(
    Compile / unmanagedSourceDirectories += (LocalRootProject / baseDirectory).value / "vt/src/main/scala",
    Compile / mainClass := Some("helixbench.VtPingPong")
  )

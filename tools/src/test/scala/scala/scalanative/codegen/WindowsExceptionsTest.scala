package scala.scalanative.codegen

import java.nio.file.Files

import org.junit.Assert._
import org.junit.Test

import scala.scalanative.build.NativeConfig

class WindowsExceptionsTest extends CodeGenSpec {

  private val source = Map(
    "Main.scala" ->
      """|object Main {
         |  def main(args: Array[String]): Unit =
         |    try println(args(0))
         |    catch { case _: Exception => println("caught") }
         |}""".stripMargin
  )

  private def personalities(
      triple: String,
      setup: NativeConfig => NativeConfig = identity
  ): Set[String] =
    codegen(
      entry = "Main",
      sources = source,
      setupConfig = c => setup(c.withTargetTriple(triple))
    ) {
      case (_, _, outfiles) =>
        val ir = outfiles.map(p => new String(Files.readAllBytes(p)))
        Set(
          "scalanative_personality",
          "scalanative_windows_eh_land",
          "__CxxFrameHandler3",
          "scalanative_cxx_eh_extract",
          "\"funclet\"(token "
        ).filter(name => ir.exists(_.contains(name)))
    }

  private val targets = Seq("x86_64-pc-windows-msvc", "aarch64-pc-windows-msvc")

  @Test def landingPadsByDefault(): Unit =
    for (triple <- targets)
      assertEquals(
        triple,
        Set("scalanative_personality", "scalanative_windows_eh_land"),
        personalities(triple)
      )

  @Test def cxxExceptionsOnRequest(): Unit =
    for (triple <- targets)
      assertEquals(
        triple,
        Set(
          "__CxxFrameHandler3",
          "scalanative_cxx_eh_extract",
          "\"funclet\"(token "
        ),
        personalities(triple, _.withCppOptions(Seq("-fcxx-exceptions")))
      )
}

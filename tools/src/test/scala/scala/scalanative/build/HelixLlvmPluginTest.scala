package scala.scalanative.build

import org.junit.Assert._
import org.junit.Test

class HelixLlvmPluginTest {
  @Test def rewritesInvalidNullBitcastLines(): Unit = {
    val cases = Seq(
      "  %cast = bitcast ptr null to ptr addrspace(1)" ->
        "  %cast = addrspacecast ptr null to ptr addrspace(1)",
      "  %cast2 = bitcast ptr null to ptr addrspace(1)" ->
        "  %cast2 = addrspacecast ptr null to ptr addrspace(1)",
      "  %123 = bitcast ptr null to ptr addrspace(1)" ->
        "  %123 = addrspacecast ptr null to ptr addrspace(1)",
      "  %.0 = bitcast ptr null to ptr addrspace(1), !dbg !42" ->
        "  %.0 = addrspacecast ptr null to ptr addrspace(1), !dbg !42",
      "  %cast = bitcast ptr null to ptr addrspace(1) ; base" ->
        "  %cast = addrspacecast ptr null to ptr addrspace(1) ; base"
    )
    for ((input, expected) <- cases) {
      assertEquals(expected, HelixLlvmPlugin.rewriteInvalidNullBitcast(input))
    }
  }

  @Test def leavesNonMatchingLinesUntouched(): Unit = {
    val unchanged = Seq(
      "  %cast = addrspacecast ptr null to ptr addrspace(1)",
      "  %cast = bitcast ptr %p to ptr addrspace(1)",
      "  %cast = bitcast i8* null to i8 addrspace(1)*",
      "  %cast = bitcast ptr null to ptr addrspace(2)",
      "  %cast = bitcast ptr null to ptr addrspace(10)",
      "  %cast = bitcast ptr null to ptr addrspace(1) extra",
      "  ; %cast = bitcast ptr null to ptr addrspace(1)",
      "  %15 = phi ptr addrspace(1) [ %11, %10 ], [ %9, %7 ]",
      ""
    )
    for (line <- unchanged) {
      val actual = HelixLlvmPlugin.rewriteInvalidNullBitcast(line)
      assertSame(line, line, actual)
    }
  }
}

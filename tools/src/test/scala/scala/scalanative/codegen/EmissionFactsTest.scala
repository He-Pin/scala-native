// SPDX-License-Identifier: Apache-2.0
// Licensed to the Apache Software Foundation (ASF) under one or more
// contributor license agreements.  See the NOTICE file distributed with
// this work for additional information regarding copyright ownership.
// The ASF licenses this file to You under the Apache License, Version 2.0
// (the "License"); you may not use this file except in compliance with
// the License.  You may obtain a copy of the License at
//
//    http://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software
// distributed under the License is distributed on an "AS IS" BASIS,
// WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
// See the License for the specific language governing permissions and
// limitations under the License.

package scala.scalanative.codegen

import org.junit.Assert._
import org.junit.Test

import scala.scalanative.build.GC

class EmissionFactsTest extends CodeGenSpec {

  /** Files declare the allocation functions of Helix with an attribute that
   *  depends on whether code can run again, whatever they contain themselves
   */
  @Test def varyWithMultiShotContinuations(): Unit = {
    def facts(define: String): Seq[Any] = {
      val source = Map(
        "Main.scala" ->
          s"""|import scala.scalanative.unsafe._
              |
              |// Stands for Continuations.multi, which is linked with this define.
              |@extern @define("$define")
              |object Continuations {
              |  def handlersReset(): Unit = extern
              |}
              |
              |object Main {
              |  def main(args: Array[String]): Unit =
              |    Continuations.handlersReset()
              |}""".stripMargin
      )
      optimize("Main", source, _.withGC(GC.helix)) {
        case (config, optimized) =>
          implicit val platform: PlatformInfo = PlatformInfo(config)
          new Metadata(optimized, config, Seq.empty).emissionFacts
      }
    }
    val multiShot = facts("__SCALANATIVE_DELIMCC_MULTISHOT")
    assertEquals(multiShot, facts("__SCALANATIVE_DELIMCC_MULTISHOT"))
    assertNotEquals(multiShot, facts("SOME_OTHER_DEFINE"))
  }
}

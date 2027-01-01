package scala.scalanative
package codegen
package llvm

import java.io.File
import java.nio.file.{Files, Path}
import java.util.concurrent.atomic.{AtomicBoolean, AtomicInteger}

import scala.collection.mutable
import scala.concurrent._
import scala.util.Success

import scala.scalanative.build
import scala.scalanative.build.ScalaNative.{dumpDefns, encodedMainClass}
import scala.scalanative.build.{Build, Config, IO}
import scala.scalanative.codegen.llvm.compat.os.OsCompat
import scala.scalanative.codegen.{Metadata => CodeGenMetadata}
import scala.scalanative.io.VirtualDirectory
import scala.scalanative.linker.ReachabilityAnalysis
import scala.scalanative.util.{Scope, partitionBy, procs}

object CodeGen {
  type IRGenerator = Future[Path]
  type IRGenerators = Seq[IRGenerator]

  /** Lower and generate code for given assembly. */
  def apply(config: build.Config, analysis: ReachabilityAnalysis.Result)(
      implicit ec: ExecutionContext
  ): Future[IRGenerators] = {
    val defns = analysis.defns
    val proxies = GenerateReflectiveProxies(analysis.dynimpls, defns)

    implicit def logger: build.Logger = config.logger
    implicit val platform: PlatformInfo = PlatformInfo(config)
    implicit val meta: CodeGenMetadata =
      new CodeGenMetadata(analysis, config, proxies)

    val generated = Generate(encodedMainClass(config), defns ++ proxies)
    val embedded = ResourceEmbedder(config)
    val rawInput = generated ++ embedded
    val input =
      if (platform.useHelixGCBarriers && config.compilerConfig.optimize &&
          config.compilerConfig.mode != build.Mode.releaseSize)
        HelixColdOutliner(rawInput)
      else rawInput
    if (config.dump)
      // The lowered program is dumped as a whole. This is not the pipeline
      // of a build without `dump`: there methods are lowered by the code
      // generation tasks, grouped by output file
      lower(input)
        .andThen { case Success(defns) => dumpDefns(config, "lowered", defns) }
        .map(emit(config, _, lowerDefinitions = false))
    else
      // Methods are lowered file by file where their code is generated:
      // lowering all first keeps a second copy of the program in memory
      Future(Lower.declarations(input))
        .map(emit(config, _, lowerDefinitions = true))
  }

  private[scalanative] def lower(
      defns: Seq[nir.Defn]
  )(implicit
      meta: CodeGenMetadata,
      logger: build.Logger,
      ec: ExecutionContext
  ): Future[Seq[nir.Defn]] = {

    val loweringJobs = partitionBy(defns)(_.name).map {
      case (_, defns) => Future(Lower(defns))
    }

    Future
      .foldLeft(loweringJobs)(mutable.UnrolledBuffer.empty[nir.Defn]) {
        case (buffer, defns) => buffer ++= defns
      }
      .map(_.toSeq)
  }

  private final val EmptyPath = "__empty"

  /** Generate code for given assembly.
   *
   *  @param lowerDefinitions
   *    the methods are not lowered yet, see [[Lower.declarations]]
   */
  private def emit(
      config: build.Config,
      assembly: Seq[nir.Defn],
      lowerDefinitions: Boolean
  )(implicit
      meta: CodeGenMetadata,
      logger: build.Logger,
      ec: ExecutionContext
  ): IRGenerators =
    Scope { implicit in =>
      // Of a method only the name, the attributes and the type are read
      val env = assembly.map(defn => defn.name -> defn).toMap
      // To be called by the thread that generates the code
      def definitions(): nir.Defn.Define => nir.Defn.Define =
        if (lowerDefinitions) Lower.definitions()
        else identity
      val outputDirPath = config.workDir.resolve("generated")
      if (Build.userConfigHasChanged(config))
        IO.deleteRecursive(outputDirPath)
      Files.createDirectories(outputDirPath)
      val outputDir = VirtualDirectory.real(outputDirPath)
      val sourceCodeCache = new SourceCodeCache(config)

      def outputFileId(defn: nir.Defn): String =
        defn.pos.source.directory
          .getOrElse(EmptyPath)

      // Under Helix + optimize + LTO.None, expose compact cross-TU helper
      // definitions to callers as `available_externally` so LLVM can inline
      // hot buffer/collection helpers across compilation units without ThinLTO
      // or duplicate symbol emission (LLVM drops un-inlined bodies before
      // object emission).
      val enableCrossTuInlineHelpers: Boolean =
        meta.platform.useHelixGCBarriers &&
          config.compilerConfig.optimize &&
          config.compilerConfig.lto == build.LTO.None &&
          config.compilerConfig.mode != build.Mode.releaseSize &&
          config.compilerConfig.sanitizer.isEmpty

      val crossTuHelpers: Map[nir.Global.Member, nir.Defn.Define] =
        if (!enableCrossTuInlineHelpers) Map.empty
        else buildCrossTuHelpers(assembly, lowerDefinitions)

      def isOneShotColdCaller(d: nir.Defn.Define): Boolean = {
        val sig = d.name.sig
        if (sig.isClinit || AllocationFastPath.isLazyInitSig(sig) ||
            HelixColdOutliner.isColdOutlinedName(d.name)) true
        else if (sig.isCtor) {
          meta.analysis.infos.get(d.name.top) match {
            case Some(cls: scala.scalanative.linker.Class) => cls.isModule
            case _                                         => false
          }
        } else false
      }

      def collectCrossTuHelpers(
          localNames: Set[nir.Global],
          loweredDefns: Seq[nir.Defn],
          lower: nir.Defn.Define => nir.Defn.Define
      ): Seq[nir.Defn.Define] =
        if (crossTuHelpers.isEmpty) Nil
        else {
          val analysis = meta.helixLoweringAnalysis
          val hop1Counts = mutable.HashMap.empty[nir.Global.Member, Int]
          loweredDefns.foreach {
            case d: nir.Defn.Define if !isOneShotColdCaller(d) =>
              collectDirectHelperCallCounts(
                d.insts,
                localNames,
                crossTuHelpers,
                hop1Counts
              )
            case _ => ()
          }
          if (hop1Counts.isEmpty) Nil
          else {
            def loweredHop1Limit(orig: nir.Defn.Define): Int =
              if (orig.attrs.inlineHint == nir.Attr.AlwaysInline)
                MaxCrossTuHop1AlwaysInlineLoweredInsts
              else if (analysis.canElideEntryYieldPoint(orig.name) ||
                  HelixColdOutliner.isOutlinedFastWrapper(orig, analysis))
                MaxCrossTuHop1FastLoweredInsts
              else MaxCrossTuHop1PlainLoweredInsts

            // Rank by descending hot direct call-site count so frequently used
            // cross-TU helpers (e.g., buffer readByte/writeByte) are never
            // displaced by cold one-off helpers, then filter on post-lowered
            // instruction count so barrier-heavy constructors never bloat `.text`.
            val rankedHop1 = hop1Counts.toSeq.sortBy {
              case (g, cnt) => (-cnt, crossTuHelpers(g).insts.length, g.mangle)
            }
            val loweredHop1 = mutable.ArrayBuffer.empty[nir.Defn.Define]
            val selectedHop1Names = mutable.HashSet.empty[nir.Global.Member]
            val h1It = rankedHop1.iterator
            while (h1It.hasNext && loweredHop1.length < MaxCrossTuHop1Imports) {
              val (g, _) = h1It.next()
              val orig = crossTuHelpers(g)
              val low = lower(orig)
              if (low.insts.length <= loweredHop1Limit(orig)) {
                loweredHop1 += low
                selectedHop1Names += g
              }
            }
            if (loweredHop1.isEmpty) Nil
            else {
              val importedNames = localNames ++ selectedHop1Names
              val hop2Counts = mutable.HashMap.empty[nir.Global.Member, Int]
              loweredHop1.foreach { d =>
                collectDirectHelperCallCounts(
                  d.insts,
                  importedNames,
                  crossTuHelpers,
                  hop2Counts
                )
              }
              val rankedHop2 = hop2Counts.toSeq
                .filter {
                  case (g, _) =>
                    crossTuHelpers(g).insts.length <= MaxCrossTuHop2Insts
                }
                .sortBy {
                  case (g, cnt) =>
                    (-cnt, crossTuHelpers(g).insts.length, g.mangle)
                }
              val loweredHop2 = mutable.ArrayBuffer.empty[nir.Defn.Define]
              val selectedHop2Names = mutable.HashSet.empty[nir.Global.Member]
              val h2It = rankedHop2.iterator
              while (h2It.hasNext && loweredHop2.length < MaxCrossTuHop2Imports) {
                val (g, _) = h2It.next()
                val low = lower(crossTuHelpers(g))
                if (low.insts.length <= MaxCrossTuHop2LoweredInsts) {
                  loweredHop2 += low
                  selectedHop2Names += g
                }
              }
              val importedNames2 = importedNames ++ selectedHop2Names
              val hop3Counts = mutable.HashMap.empty[nir.Global.Member, Int]
              loweredHop2.foreach { d =>
                collectDirectHelperCallCounts(
                  d.insts,
                  importedNames2,
                  crossTuHelpers,
                  hop3Counts
                )
              }
              val rankedHop3 = hop3Counts.toSeq
                .filter {
                  case (g, _) =>
                    analysis.isLeafFastCallee(g) &&
                      crossTuHelpers(g).insts.length <= MaxCrossTuHop3Insts
                }
                .sortBy {
                  case (g, cnt) =>
                    (-cnt, crossTuHelpers(g).insts.length, g.mangle)
                }
              val loweredHop3 = mutable.ArrayBuffer.empty[nir.Defn.Define]
              val h3It = rankedHop3.iterator
              while (h3It.hasNext && loweredHop3.length < MaxCrossTuHop3Imports) {
                val (g, _) = h3It.next()
                val low = lower(crossTuHelpers(g))
                if (low.insts.length <= MaxCrossTuHop3LoweredInsts) {
                  loweredHop3 += low
                }
              }
              (loweredHop1 ++ loweredHop2 ++ loweredHop3)
                .sortBy(_.name.mangle)
                .toSeq
            }
          }
        }

      // Partition into multiple LLVM IR files proportional to number
      // of available processors. This prevents LLVM from optimizing
      // across IR module boundary unless LTO is turned on.
      def separate(): IRGenerators =
        partitionBy(assembly, procs)(outputFileId).toSeq.map {
          case (id, unlowered) =>
            Future {
              if (enableCrossTuInlineHelpers) {
                val lower = definitions()
                val defns = unlowered.map {
                  case defn: nir.Defn.Define => lower(defn)
                  case defn                  => defn
                }
                val localNames = unlowered.iterator.map(_.name).toSet
                val imported = collectCrossTuHelpers(localNames, defns, lower)
                val sorted = defns.sortBy(_.name)
                Impl(env, sorted, sourceCodeCache, identity, imported)
                  .gen(id.toString, outputDir)
              } else {
                val sorted = unlowered.sortBy(_.name)
                Impl(env, sorted, sourceCodeCache, definitions())
                  .gen(id.toString, outputDir)
              }
            }
        }

      // Incremental compilation code generation
      def separateIncrementally(): IRGenerators = {
        val ctx = new IncrementalCodeGenContext(config, meta)
        ctx.collectFromPreviousState()

        // Partition into multiple LLVM IR files per Scala source file originated from.
        // We previously partitioned LLVM IR files by package.
        // However, this caused issues with the Darwin linker when generating N_OSO symbols,
        // if a single Scala source file generates multiple LLVM IR files with the compilation unit DIEs
        // referencing the same Scala source file.
        // Because, the Darwin linker distinguishes compilation unit DIEs (debugging information entries)
        // by their DW_AT_name, DW_comp_dir attribute, and the object files' timestamps.
        // If the CU DIEs and timestamps are duplicated, the Darwin linker cannot distinguish the DIEs,
        // and one of the duplicates will be ignored.
        // As a result, the N_OSO symbol (which points to the object file path) is missing in the final binary,
        // and dsymutil fails to link some debug symbols from object files.
        // see: https://github.com/scala-native/scala-native/issues/3458#issuecomment-1701036738
        //
        // To address this issue, we partition into multiple LLVM IR files per Scala source file originated from.
        // This will ensure that each LLVM IR file only references a single Scala source file,
        // which will prevent the Darwin linker failing to generate N_OSO symbols.
        val llvmIRGenerators = assembly.groupBy(outputFileId).toSeq.map {
          case (dir, unlowered) =>
            Future {
              // The reuse of a file is decided by its lowered definitions
              val lower = definitions()
              val defns = unlowered.map {
                case defn: nir.Defn.Define => lower(defn)
                case defn                  => defn
              }
              val localNames = unlowered.iterator.map(_.name).toSet
              val imported = collectCrossTuHelpers(localNames, defns, lower)
              val hash = dir.hashCode().toHexString
              val extension =
                ir.ModuleWriter(config.compilerConfig.emitTextualIR)
                  .fileExtension
              val outFile = outputDirPath.resolve(s"$hash.$extension")
              val ownerDirectory = outFile.getParent()

              ctx.addEntry(
                hash,
                if (imported.isEmpty) defns else defns ++ imported
              )
              // Also if the output is missing, e.g. removed by a build in the
              // other format
              if (ctx.shouldCompile(hash) || !Files.exists(outFile)) {
                val sorted = defns.sortBy(_.name)
                if (!Files.exists(ownerDirectory))
                  Files.createDirectories(ownerDirectory)
                Impl(env, sorted, sourceCodeCache, identity, imported)
                  .gen(hash, outputDir)
              } else {
                assert(ownerDirectory.toFile.exists())
                config.logger.debug(
                  s"Content of directory in $dir has not changed, skiping generation of $hash.$extension"
                )
                outFile
              }
            }
        }
        // The last file to finish saves the keys before completing
        val remaining = new AtomicInteger(llvmIRGenerators.size)
        val failed = new AtomicBoolean(false)
        llvmIRGenerators.map(_.transform { result =>
          if (result.isFailure) failed.set(true)
          if (remaining.decrementAndGet() == 0)
            ctx.finish(succeeded = !failed.get())
          result
        })
      }

      val maybeBuildInfoGenerator = new Impl.BuildInfoCodegen(env)
        .generateIfSupported(outputDir, config)
        .map(Future.successful)

      val llvmIRGenerators =
        if (config.compilerConfig.useIncrementalCompilation)
          separateIncrementally()
        else separate()
      // Release-size keeps binaries small, frames are named `module+0xoffset`
      val maybeSymbolTableGenerator =
        if (config.usesSymbolTable) Some(Future {
          val withEntries = config.mode != build.Mode.releaseSize
          SymbolTableCodeGen(env, assembly, outputDirPath, withEntries)
        })
        else None

      llvmIRGenerators ++ maybeBuildInfoGenerator ++ maybeSymbolTableGenerator
    }

  private final val MaxCrossTuHop1Imports = 40
  private final val MaxCrossTuHop2Imports = 16
  private final val MaxCrossTuHop2Insts = 36
  private final val MaxCrossTuHop3Imports = 6
  private final val MaxCrossTuHop3Insts = 28
  private final val MaxCrossTuHop1PlainLoweredInsts = 220
  private final val MaxCrossTuHop1FastLoweredInsts = 260
  private final val MaxCrossTuHop1AlwaysInlineLoweredInsts = 360
  private final val MaxCrossTuHop2LoweredInsts = 120
  private final val MaxCrossTuHop3LoweredInsts = 72

  private def hasModuleLocalConstVal(insts: Seq[nir.Inst]): Boolean = {
    var found = false
    val checker = new nir.Traverse {
      override def onVal(value: nir.Val): Unit =
        if (!found) {
          value match {
            case _: nir.Val.String | _: nir.Val.Const | _: nir.Val.ArrayValue |
                _: nir.Val.StructValue =>
              found = true
            case _ =>
              super.onVal(value)
          }
        }
    }
    checker.onInsts(insts)
    found
  }

  private def buildCrossTuHelpers(
      assembly: Seq[nir.Defn],
      isUnlowered: Boolean
  )(implicit meta: CodeGenMetadata): Map[nir.Global.Member, nir.Defn.Define] = {
    val analysis = meta.helixLoweringAnalysis
    val refs = meta.analysis.references
    val maxPlain = if (isUnlowered) 64 else 140
    val maxYieldElided = if (isUnlowered) 80 else 160
    val maxAlwaysInline = if (isUnlowered) 120 else 240
    val out = Map.newBuilder[nir.Global.Member, nir.Defn.Define]
    assembly.foreach {
      case d: nir.Defn.Define
          if d.insts.nonEmpty &&
            !d.attrs.isExtern &&
            !d.attrs.isStub &&
            d.attrs.opt != nir.Attr.NoOpt &&
            d.attrs.inlineHint != nir.Attr.NoInline &&
            d.attrs.targetFeatures.isEmpty &&
            !d.hasUnwind &&
            !d.hasStackalloc &&
            !d.name.sig.isExtern &&
            !d.name.sig.isClinit &&
            !d.name.sig.isGenerated &&
            !ExternalThreadEntry.shouldGuard(d) &&
            !HelixColdOutliner.isColdOutlinedName(d.name) &&
            !refs.isSelfRecursive(d.name) &&
            d.insts.exists(_.isInstanceOf[nir.Inst.Ret]) &&
            (d.insts.length <= maxPlain ||
            (d.insts.length <= maxYieldElided &&
            (analysis.canElideEntryYieldPoint(d.name) ||
            HelixColdOutliner.isOutlinedFastWrapper(d, analysis))) ||
            (d.attrs.inlineHint == nir.Attr.AlwaysInline &&
            d.insts.length <= maxAlwaysInline)) &&
            !hasModuleLocalConstVal(d.insts) =>
        out += (d.name -> d)
      case _ => ()
    }
    out.result()
  }

  private def collectDirectHelperCallCounts(
      insts: Seq[nir.Inst],
      excluded: Set[nir.Global],
      candidates: Map[nir.Global.Member, nir.Defn.Define],
      dest: mutable.HashMap[nir.Global.Member, Int]
  ): Unit = {
    val it = insts.iterator
    while (it.hasNext) {
      it.next() match {
        case nir.Inst.Let(
              _,
              nir.Op.Call(_, nir.Val.Global(callee: nir.Global.Member, _), _),
              _
            ) if !excluded.contains(callee) && candidates.contains(callee) =>
          dest(callee) = dest.getOrElse(callee, 0) + 1
        case _ => ()
      }
    }
  }

  private object Impl {
    import scala.scalanative.codegen.llvm.AbstractCodeGen
    def apply(
        env: Map[nir.Global, nir.Defn],
        defns: Seq[nir.Defn],
        sourcesCache: SourceCodeCache,
        lower: nir.Defn.Define => nir.Defn.Define,
        availableExternally: Seq[nir.Defn.Define] = Nil
    )(implicit
        meta: CodeGenMetadata
    ): AbstractCodeGen =
      new StdCodeGen(env, defns, sourcesCache, lower, availableExternally)

    private class StdCodeGen(
        env: Map[nir.Global, nir.Defn],
        defns: Seq[nir.Defn],
        sourcesCache: SourceCodeCache,
        lower: nir.Defn.Define => nir.Defn.Define,
        availableExternally: Seq[nir.Defn.Define]
    )(implicit
        meta: CodeGenMetadata
    ) extends AbstractCodeGen(env, defns, availableExternally) {
      override def sourceCodeCache: SourceCodeCache = sourcesCache
      override protected def lowered(defn: nir.Defn.Define): nir.Defn.Define =
        lower(defn)
    }

    class BuildInfoCodegen(env: Map[nir.Global, nir.Defn])(implicit
        meta: CodeGenMetadata
    ) extends AbstractCodeGen(env, Nil) {
      import meta.config
      val buildInfos: Map[String, Any] = Map(
        "Sanitizer" -> config.sanitizer.map(_.name).getOrElse("disabled"),
        "Debug metadata" -> config.sourceLevelDebuggingConfig.enabled,
        "Embed resources" -> config.embedResources,
        "GC" -> config.gc,
        "LTO" -> config.lto,
        "Link stubs" -> config.linkStubs,
        "Mode" -> config.mode,
        "Multithreading" -> config.multithreadingSupport,
        "Optimize" -> config.optimize
      )

      /* Enable feature only where known to work. Add to list as experience grows
       * FreeBSD uses elf format so it _should_ work, but it has not been
       * exercised.
       */

      def generateIfSupported(
          dir: VirtualDirectory,
          config: build.Config
      ): Option[Path] =
        if (config.targetsLinux) Some(gen("", dir))
        else None

      // Only metadata
      override protected def moduleTriple: String = null

      override def gen(unused: String, dir: VirtualDirectory): Path = {
        if (generateDebugMetadata) {
          val snVersion = scala.scalanative.nir.Versions.current
          val compilerInfo = s"Scala Native v$snVersion"
          val buildInfo = buildInfos
            .map { case (key, value) => s"$key: $value" }
            .mkString(", ")

          // From lld.llvm.org doc: readelf --string-dump .comment <output-file>
          moduleBuilder.namedMetadata(
            "llvm.ident",
            moduleBuilder.metadata.tuple(
              moduleBuilder.metadata.str(s"$compilerInfo ($buildInfo)")
            )
          )
        }
        write(dir, "__buildInfo")
      }
      override def sourceCodeCache: SourceCodeCache =
        throw new UnsupportedOperationException()
    }
  }

  private[scalanative] def depends(implicit
      platform: PlatformInfo
  ): Seq[nir.Global] = {
    val buf = mutable.UnrolledBuffer.empty[nir.Global]
    buf ++= Lower.depends
    buf ++= Generate.depends
    buf.toSeq
  }
}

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

      def collectCrossTuHelpers(
          localNames: Set[nir.Global],
          loweredDefns: Seq[nir.Defn],
          lower: nir.Defn.Define => nir.Defn.Define
      ): Seq[nir.Defn.Define] =
        if (crossTuHelpers.isEmpty) Nil
        else {
          val hop1 = mutable.HashSet.empty[nir.Global.Member]
          loweredDefns.foreach {
            case d: nir.Defn.Define =>
              collectDirectHelperCalls(
                d.insts,
                localNames,
                crossTuHelpers,
                hop1
              )
            case _ => ()
          }
          if (hop1.isEmpty) Nil
          else {
            val selectedHop1 = hop1.toSeq
              .sortBy(g => (crossTuHelpers(g).insts.length, g.mangle))
              .take(MaxCrossTuHop1Imports)
            val loweredHop1 = selectedHop1.map(g => lower(crossTuHelpers(g)))
            val importedNames = localNames ++ selectedHop1
            val hop2 = mutable.HashSet.empty[nir.Global.Member]
            loweredHop1.foreach { d =>
              collectDirectHelperCalls(
                d.insts,
                importedNames,
                crossTuHelpers,
                hop2
              )
            }
            val selectedHop2 = hop2.toSeq
              .filter(g =>
                crossTuHelpers(g).insts.length <= MaxCrossTuHop2Insts
              )
              .sortBy(g => (crossTuHelpers(g).insts.length, g.mangle))
              .take(MaxCrossTuHop2Imports)
            val loweredHop2 = selectedHop2.map(g => lower(crossTuHelpers(g)))
            val importedNames2 = importedNames ++ selectedHop2
            val hop3 = mutable.HashSet.empty[nir.Global.Member]
            loweredHop2.foreach { d =>
              collectDirectHelperCalls(
                d.insts,
                importedNames2,
                crossTuHelpers,
                hop3
              )
            }
            val analysis = meta.helixLoweringAnalysis
            val selectedHop3 = hop3.toSeq
              .filter(g =>
                analysis.isLeafFastCallee(g) &&
                  crossTuHelpers(g).insts.length <= 28
              )
              .sortBy(g => (crossTuHelpers(g).insts.length, g.mangle))
              .take(12)
            val loweredHop3 = selectedHop3.map(g => lower(crossTuHelpers(g)))
            (loweredHop1 ++ loweredHop2 ++ loweredHop3).sortBy(_.name.mangle)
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
        val llvmIRGenerators = sourcePartitions(assembly, outputFileId).map {
          case (id, unlowered) =>
            Future {
              // The reuse of a file is decided by its lowered definitions
              val lower = definitions()
              val defns = unlowered.map {
                case defn: nir.Defn.Define => lower(defn)
                case defn                  => defn
              }
              val localNames = unlowered.iterator.map(_.name).toSet
              val imported = collectCrossTuHelpers(localNames, defns, lower)
              val hash = id.name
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
                  s"Content of ${id.directory} has not changed, skiping generation of $hash.$extension"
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

  /** A part of the program generated into one file.
   *
   *  @param chunk
   *    index of the part of the directory, None if it is not split
   */
  private[codegen] case class SourcePartition(
      directory: String,
      chunk: Option[Int]
  ) {
    def name: String = {
      val hash = directory.hashCode().toHexString
      chunk.fold(hash)(idx => s"$hash-$idx")
    }
  }

  /** Instructions of a source directory above which it is split.
   *
   *  LLVM compiles a file using a single thread, the build is at least as long
   *  as the compilation of the largest one. The limit is high enough to keep
   *  almost every directory whole, as LLVM does not inline across the files.
   */
  private[codegen] final val MaxPartitionInsts = 400000

  /** Groups definitions by the source directory they originate from.
   *
   *  Directories exceeding `maxInsts` are split into parts of a similar size
   *  holding neighbouring source files. A source file is never split: see the
   *  comment about debug information in `separateIncrementally`. A directory
   *  consisting mostly of a single file stays whole, a split would not shorten
   *  the compilation of its largest part.
   *
   *  The largest partitions are generated first. They take the longest to
   *  compile, started last they would leave the other threads idle at the end
   *  of the build.
   */
  private[codegen] def sourcePartitions(
      defns: Seq[nir.Defn],
      directoryOf: nir.Defn => String,
      maxInsts: Int = MaxPartitionInsts
  ): Seq[(SourcePartition, Seq[nir.Defn])] = {
    def weigh(defns: Seq[nir.Defn]): Long = defns.foldLeft(0L) {
      case (acc, defn: nir.Defn.Define) => acc + defn.insts.size + 1
      case (acc, _)                     => acc + 1
    }

    def split(
        defns: Seq[nir.Defn],
        weight: Long
    ): Seq[(Seq[nir.Defn], Long)] = {
      val target = weight / ((weight + maxInsts - 1) / maxInsts)
      val parts = mutable.ListBuffer.empty[(Seq[nir.Defn], Long)]
      val part = mutable.ListBuffer.empty[nir.Defn]
      var partWeight = 0L
      def flush(): Unit = {
        parts += part.toList -> partWeight
        part.clear()
        partWeight = 0L
      }
      defns
        .groupBy(_.pos.source.filename.getOrElse(""))
        .toSeq
        .sortBy(_._1)
        .foreach {
          case (_, fileDefns) =>
            val fileWeight = weigh(fileDefns)
            if (part.nonEmpty && partWeight + fileWeight / 2 > target) flush()
            part ++= fileDefns
            partWeight += fileWeight
        }
      flush()
      parts.toList
    }

    val partitions = defns.groupBy(directoryOf).toSeq.flatMap {
      case (directory, defns) =>
        val weight = weigh(defns)
        val parts =
          if (weight <= maxInsts) Nil
          else split(defns, weight)
        if (parts.isEmpty || parts.map(_._2).max > weight / 4 * 3)
          (SourcePartition(directory, None), defns, weight) :: Nil
        else
          parts.zipWithIndex.map {
            case ((defns, weight), idx) =>
              (SourcePartition(directory, Some(idx)), defns, weight)
          }
    }
    partitions
      .sortBy { case (id, _, weight) => (-weight, id.name) }
      .map { case (id, defns, _) => (id, defns) }
  }

  private final val MaxCrossTuHop1Imports = 48
  private final val MaxCrossTuHop2Imports = 24
  private final val MaxCrossTuHop2Insts = 36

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

  private def collectDirectHelperCalls(
      insts: Seq[nir.Inst],
      excluded: Set[nir.Global],
      candidates: Map[nir.Global.Member, nir.Defn.Define],
      dest: mutable.HashSet[nir.Global.Member]
  ): Unit = {
    val it = insts.iterator
    while (it.hasNext) {
      it.next() match {
        case nir.Inst.Let(
              _,
              nir.Op.Call(_, nir.Val.Global(callee: nir.Global.Member, _), _),
              _
            ) if !excluded.contains(callee) && candidates.contains(callee) =>
          dest += callee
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

// SPDX-License-Identifier: Apache-2.0
//
// Copyright 2026 Scala Native Contributors

// The Helix statepoint plugin as a program of its own.
//
//   helix-standalone [--target=T] [-O<level>] [-mllvm OPTION]... IN -o OUT.bc
//
// The clang of the LLVM releases for Windows can't load a pass plugin: it
// exports none of the symbols that a plugin needs. This program holds the
// optimizer and the plugin. It takes the place of the optimizer of clang, which
// then only generates the machine code:
//
//   helix-standalone --target=T -O3 a.ll -o a.bc
//   clang --target=T -O3 -Xclang -disable-llvm-passes -c a.bc -o a.o
//
// The stack maps come out in the format of LLVM, since that clang doesn't know
// the more compact one of the plugin.

#include "HelixStatepointPlugin.cpp"

#include "llvm/Bitcode/BitcodeWriter.h"
#include "llvm/IRReader/IRReader.h"
#include "llvm/MC/TargetRegistry.h"
#include "llvm/Passes/StandardInstrumentations.h"
#include "llvm/Support/CommandLine.h"
#include "llvm/Support/FileSystem.h"
#include "llvm/Support/SourceMgr.h"
#include "llvm/Support/TargetSelect.h"
#include "llvm/Support/ToolOutputFile.h"
#include "llvm/Target/TargetMachine.h"
#include "llvm/Target/TargetOptions.h"
#if LLVM_VERSION_MAJOR >= 17
#include "llvm/TargetParser/Host.h"
#else
#include "llvm/Support/Host.h"
#endif

namespace {

constexpr const char *kTarget = "--target=";

struct Arguments {
  std::string Input, Output, Target;
  OptimizationLevel Level = OptimizationLevel::O3;
  unsigned Speed = 3;
  bool Vectorize = true;
  /// The options of LLVM, passed as `-mllvm OPTION` like to clang.
  SmallVector<const char *, 8> Llvm{"helix-standalone"};
};

[[noreturn]] void fail(const Twine &Message) {
  errs() << "helix-standalone: " << Message << "\n";
  std::exit(1);
}

/// Takes over the level that `Option` stands for, if it is one.
bool readLevel(StringRef Option, Arguments &Args) {
  static const struct {
    const char *Name;
    OptimizationLevel Level;
    unsigned Speed;
    bool Vectorize;
  } Levels[] = {
      {"-O0", OptimizationLevel::O0, 0, false},
      {"-O", OptimizationLevel::O1, 1, false},
      {"-Og", OptimizationLevel::O1, 1, false},
      {"-O1", OptimizationLevel::O1, 1, false},
      {"-O2", OptimizationLevel::O2, 2, true},
      {"-O3", OptimizationLevel::O3, 3, true},
#if LLVM_VERSION_MAJOR >= 23
      // Only attributes of the functions ask for small code there.
      {"-Os", OptimizationLevel::O2, 2, true},
      {"-Oz", OptimizationLevel::O2, 2, false},
#else
      {"-Os", OptimizationLevel::Os, 2, true},
      {"-Oz", OptimizationLevel::Oz, 2, false},
#endif
  };
  for (const auto &L : Levels) {
    if (Option != L.Name) continue;
    Args.Level = L.Level;
    Args.Speed = L.Speed;
    Args.Vectorize = L.Vectorize;
    return true;
  }
  return false;
}

Arguments parseArguments(int Argc, char **Argv) {
  Arguments Result;
  for (int I = 1; I < Argc; ++I) {
    StringRef Arg = Argv[I];
    if (Arg == "-o") {
      if (++I == Argc) fail("-o needs a file");
      Result.Output = Argv[I];
    } else if (Arg == "-mllvm") {
      if (++I == Argc) fail("-mllvm needs an option");
      Result.Llvm.push_back(Argv[I]);
    } else if (Arg.substr(0, strlen(kTarget)) == kTarget) {
      Result.Target = Arg.drop_front(strlen(kTarget)).str();
    } else if (readLevel(Arg, Result)) {
      continue;
    } else if (!Arg.empty() && Arg[0] == '-') {
      fail("unknown option " + Arg);
    } else if (Result.Input.empty()) {
      Result.Input = Arg.str();
    } else {
      fail("more than one input: " + Arg);
    }
  }
  if (Result.Input.empty() || Result.Output.empty())
    fail("usage: helix-standalone [--target=T] [-O<level>] "
         "[-mllvm OPTION]... IN -o OUT.bc");
  return Result;
}

/// As clang sets up its own pipeline at that level.
PipelineTuningOptions tuningOf(const Arguments &Args) {
  PipelineTuningOptions Options;
  Options.LoopUnrolling = Args.Speed > 1;
  Options.LoopInterleaving = Args.Speed > 1;
  Options.LoopVectorization = Args.Vectorize;
  Options.SLPVectorization = Args.Speed > 1;
  Options.CallGraphProfile = true;
  return Options;
}

std::unique_ptr<TargetMachine> machineFor(Module &M, unsigned Speed) {
  std::string Error;
#if LLVM_VERSION_MAJOR >= 21
  const Triple &Name = M.getTargetTriple();
  const Target *T = TargetRegistry::lookupTarget(Name, Error);
#else
  const std::string &Name = M.getTargetTriple();
  const Target *T = TargetRegistry::lookupTarget(Name, Error);
#endif
  if (T == nullptr) fail(Error);
  TargetOptions Options;
#if LLVM_VERSION_MAJOR >= 18
  using CodeLevel = CodeGenOptLevel;
#else
  using CodeLevel = CodeGenOpt::Level;
#endif
  CodeLevel Level = Speed == 0   ? CodeLevel::None
                    : Speed == 3 ? CodeLevel::Aggressive
                                 : CodeLevel::Default;
  // As clang by default. Where the build asks for another processor, the
  // functions name it and its features.
  Triple Target(Name);
  StringRef Cpu;
  if (Target.getArch() == Triple::x86_64) Cpu = "x86-64";
  else if (Target.isAArch64() && Target.isMacOSX()) Cpu = "apple-m1";
  return std::unique_ptr<TargetMachine>(T->createTargetMachine(
      Name, Cpu, "", Options, Reloc::PIC_, std::nullopt, Level));
}

} // namespace

int main(int Argc, char **Argv) {
  Arguments Args = parseArguments(Argc, Argv);
  InitializeAllTargetInfos();
  InitializeAllTargets();
  InitializeAllTargetMCs();
  InitializeAllAsmPrinters();
  InitializeAllAsmParsers();
  cl::ParseCommandLineOptions(Args.Llvm.size(), Args.Llvm.data());

  LLVMContext Context;
  SMDiagnostic Diagnostic;
  std::unique_ptr<Module> M = parseIRFile(Args.Input, Diagnostic, Context);
  if (!M) {
    Diagnostic.print("helix-standalone", errs());
    return 1;
  }
#if LLVM_VERSION_MAJOR >= 21
  if (!Args.Target.empty())
    M->setTargetTriple(Triple(Triple::normalize(Args.Target)));
  else if (M->getTargetTriple().empty())
    M->setTargetTriple(Triple(sys::getDefaultTargetTriple()));
#else
  if (!Args.Target.empty())
    M->setTargetTriple(Triple::normalize(Args.Target));
  else if (M->getTargetTriple().empty())
    M->setTargetTriple(sys::getDefaultTargetTriple());
#endif
  std::unique_ptr<TargetMachine> Machine = machineFor(*M, Args.Speed);
  if (!Machine) fail("no code generator for " + Args.Target);
  M->setDataLayout(Machine->createDataLayout());
  // The plugin keeps references in slots there and writes their table during
  // code generation, which is the task of another process here.
  if (M->getDataLayout().getPointerSize() < 8)
    fail("32-bit targets need a clang that loads the plugin");

  helix::StandardStackMapsOnly = true;

  // Passes learn from these callbacks to leave `optnone` functions alone.
  PassInstrumentationCallbacks Callbacks;
  StandardInstrumentations Standard(Context, /*DebugLogging=*/false);
  Standard.registerCallbacks(Callbacks);

  PassBuilder PB(Machine.get(), tuningOf(Args), std::nullopt, &Callbacks);
  llvmGetPassPluginInfo().RegisterPassBuilderCallbacks(PB);
  LoopAnalysisManager LAM;
  FunctionAnalysisManager FAM;
  CGSCCAnalysisManager CGAM;
  ModuleAnalysisManager MAM;
  PB.registerModuleAnalyses(MAM);
  PB.registerCGSCCAnalyses(CGAM);
  PB.registerFunctionAnalyses(FAM);
  PB.registerLoopAnalyses(LAM);
  PB.crossRegisterProxies(LAM, FAM, CGAM, MAM);
  ModulePassManager MPM = Args.Level == OptimizationLevel::O0
                              ? PB.buildO0DefaultPipeline(Args.Level)
                              : PB.buildPerModuleDefaultPipeline(Args.Level);
  MPM.run(*M, MAM);

  std::error_code Failure;
  ToolOutputFile Out(Args.Output, Failure, sys::fs::OF_None);
  if (Failure) fail(Args.Output + ": " + Failure.message());
  // The order of the uses has a say in the code that clang generates.
  WriteBitcodeToFile(*M, Out.os(), /*ShouldPreserveUseListOrder=*/true);
  Out.keep();
  return 0;
}

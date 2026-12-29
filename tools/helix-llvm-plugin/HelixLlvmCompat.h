// SPDX-License-Identifier: Apache-2.0
//
// Copyright 2026 Scala Native Contributors
//
// The parts of the LLVM plugin interface that differ between the supported
// LLVM versions (16 to 23). Shared by the Helix pass plugins, so that a new
// LLVM release is handled here and not in each pass.

#ifndef SCALANATIVE_HELIX_LLVM_COMPAT_H
#define SCALANATIVE_HELIX_LLVM_COMPAT_H

#include "llvm/ADT/ArrayRef.h"
#include "llvm/Config/llvm-config.h"
#include "llvm/IR/Instruction.h"
#include "llvm/IR/Intrinsics.h"
#include "llvm/IR/Module.h"
#include "llvm/Passes/PassBuilder.h"
// LLVM 22 moved the plugin interface out of Passes.
#if __has_include("llvm/Plugins/PassPlugin.h")
#include "llvm/Plugins/PassPlugin.h"
#else
#include "llvm/Passes/PassPlugin.h"
#endif

#include <cstdint>

namespace helix {

// LLVM 20 renamed Intrinsic::getDeclaration.
inline llvm::Function *getIntrinsicDecl(llvm::Module *M, llvm::Intrinsic::ID ID,
                                        llvm::ArrayRef<llvm::Type *> Tys = {}) {
#if LLVM_VERSION_MAJOR >= 20
  return llvm::Intrinsic::getOrInsertDeclaration(M, ID, Tys);
#else
  return llvm::Intrinsic::getDeclaration(M, ID, Tys);
#endif
}

// Where to insert a new instruction so that it runs right before `I`. Newer
// LLVM versions take the position as an iterator and deprecate the pointer.
#if LLVM_VERSION_MAJOR >= 20
inline llvm::BasicBlock::iterator before(llvm::Instruction *I) {
  return I->getIterator();
}
#else
inline llvm::Instruction *before(llvm::Instruction *I) { return I; }
#endif

// A cast from a pointer to a number. LLVM 22 has a second one, which keeps the
// address alone.
inline bool isPointerToNumber(const llvm::Value *V) {
  const auto *I = llvm::dyn_cast<llvm::Instruction>(V);
  if (!I) return false;
#if LLVM_VERSION_MAJOR >= 22
  if (I->getOpcode() == llvm::Instruction::PtrToAddr) return true;
#endif
  return I->getOpcode() == llvm::Instruction::PtrToInt;
}

// Sentinel pointers for hand-written DenseMap keys. LLVM 23 stopped asking a
// DenseMapInfo for them; the older versions still do.
template <typename T> inline T *denseMapEmptyPointer() {
  return reinterpret_cast<T *>(~static_cast<uintptr_t>(0) << 12);
}
template <typename T> inline T *denseMapTombstonePointer() {
  return reinterpret_cast<T *>(~static_cast<uintptr_t>(1) << 12);
}

// Pipeline hooks. Each one calls `AddPasses(MPM, Level)` when a pipeline that
// produces the module handed to code generation is built: a compile without
// LTO, a ThinLTO backend, or the full LTO link. The pre-link half of an LTO
// compile is skipped where LLVM tells it apart (LLVM 20 and later); on older
// versions the build does not load the plugins for that half.

// Before the first simplification of such a module, except in the full LTO
// link, which starts on registerFullLinkTimeOptimizationEarlyEPCallback with
// the same signature in every version.
template <typename Fn>
inline void atModuleStart(llvm::PassBuilder &PB, Fn AddPasses) {
#if LLVM_VERSION_MAJOR >= 20
  PB.registerPipelineEarlySimplificationEPCallback(
      [AddPasses](llvm::ModulePassManager &MPM, llvm::OptimizationLevel Level,
                  llvm::ThinOrFullLTOPhase Phase) {
        if (Phase == llvm::ThinOrFullLTOPhase::ThinLTOPreLink ||
            Phase == llvm::ThinOrFullLTOPhase::FullLTOPreLink) {
          return;
        }
        AddPasses(MPM, Level);
      });
#else
  PB.registerPipelineEarlySimplificationEPCallback(
      [AddPasses](llvm::ModulePassManager &MPM, llvm::OptimizationLevel Level) {
        AddPasses(MPM, Level);
      });
#endif
}

// After the last optimization of such a module. The full LTO pipeline ends on
// a hook of its own in every version.
template <typename Fn>
inline void atModuleEnd(llvm::PassBuilder &PB, Fn AddPasses) {
#if LLVM_VERSION_MAJOR >= 20
  PB.registerOptimizerLastEPCallback(
      [AddPasses](llvm::ModulePassManager &MPM, llvm::OptimizationLevel Level,
                  llvm::ThinOrFullLTOPhase Phase) {
        if (Phase == llvm::ThinOrFullLTOPhase::ThinLTOPreLink ||
            Phase == llvm::ThinOrFullLTOPhase::FullLTOPreLink) {
          return;
        }
        AddPasses(MPM, Level);
      });
#else
  PB.registerOptimizerLastEPCallback(
      [AddPasses](llvm::ModulePassManager &MPM, llvm::OptimizationLevel Level) {
        AddPasses(MPM, Level);
      });
#endif
  PB.registerFullLinkTimeOptimizationLastEPCallback(
      [AddPasses](llvm::ModulePassManager &MPM, llvm::OptimizationLevel Level) {
        AddPasses(MPM, Level);
      });
}

} // namespace helix

#endif // SCALANATIVE_HELIX_LLVM_COMPAT_H

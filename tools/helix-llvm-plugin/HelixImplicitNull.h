// SPDX-License-Identifier: Apache-2.0
//
// Copyright 2026 Scala Native Contributors
//
// Null checks that the hardware can do.
//
// Most accesses of a field follow a test of the reference for null that never
// succeeds in a correct program. The access itself faults on the page at
// address 0, so the test is not needed when the fault can be told apart from
// other faults and the exception can be thrown from there. LLVM has a machine
// pass that does the first half (-enable-implicit-null-checks,
// https://llvm.org/docs/FaultMaps.html): where the access is close enough to
// its test and its offset small enough, it removes the test and lists the
// access together with the code for null. implicitNullChecks.c does the second.
//
// That pass only looks at branches with the metadata `!make.implicit`, since
// a fault costs far more than a test. This adds it to the tests that throw a
// NullPointerException, and to no others: a test for null that a program
// makes itself may well succeed most of the time.
//
// The metadata changes nothing without the option.

#ifndef SCALANATIVE_HELIX_IMPLICIT_NULL_H
#define SCALANATIVE_HELIX_IMPLICIT_NULL_H

#include "HelixLlvmCompat.h"

#include "llvm/IR/BasicBlock.h"
#include "llvm/IR/Constants.h"
#include "llvm/IR/DataLayout.h"
#include "llvm/IR/Function.h"
#include "llvm/IR/InstrTypes.h"
#include "llvm/IR/Instructions.h"
#include "llvm/IR/LLVMContext.h"
#include "llvm/IR/Metadata.h"
#include "llvm/IR/Module.h"
#include "llvm/IR/Operator.h"
#include "llvm/Support/CommandLine.h"
#if LLVM_VERSION_MAJOR >= 17
#include "llvm/TargetParser/Triple.h"
#else
#include "llvm/ADT/Triple.h"
#endif

namespace helix {

// Whether `BB` throws a NullPointerException, itself or after one jump.
inline bool throwsNullPointer(const llvm::BasicBlock *BB) {
  for (int Step = 0; BB && Step < 2; Step++) {
    for (const llvm::Instruction &I : *BB) {
      // The callee is an argument once the call is a statepoint.
      if (!llvm::isa<llvm::CallBase>(I)) continue;
      for (const llvm::Use &U : I.operands()) {
        auto *Callee = llvm::dyn_cast<llvm::Function>(U.get());
        if (Callee && Callee->getName() ==
                          "_SM34scala.scalanative.runtime.package$"
                          "D16throwNullPointernEO") {
          return true;
        }
      }
    }
    BB = BB->getSingleSuccessor();
  }
  return false;
}

// Whether anything below `Ref` is accessed. For null that is the end of the
// address space, and a processor that keeps programs away from the kernel's
// half of it may report the fault without an address.
inline bool hasAccessBelow(const llvm::Value *Ref, const llvm::DataLayout &DL) {
  for (const llvm::User *U : Ref->users()) {
    auto *Address = llvm::dyn_cast<llvm::GEPOperator>(U);
    if (!Address || Address->getPointerOperand() != Ref) continue;
    llvm::APInt Offset(DL.getIndexTypeSizeInBits(Address->getType()), 0);
    if (Address->accumulateConstantOffset(DL, Offset) && Offset.isNegative()) {
      return true;
    }
  }
  return false;
}

// Returns the number of branches that were marked.
inline unsigned markImplicitNullChecks(llvm::Function &F) {
  unsigned Marked = 0;
  for (llvm::BasicBlock &BB : F) {
    auto *Br = llvm::dyn_cast<llvm::BranchInst>(BB.getTerminator());
    if (!Br || !Br->isConditional()) continue;
    auto *Test = llvm::dyn_cast<llvm::ICmpInst>(Br->getCondition());
    if (!Test || !Test->isEquality() ||
        !llvm::isa<llvm::ConstantPointerNull>(Test->getOperand(1))) {
      continue;
    }
    bool NullIsTrue = Test->getPredicate() == llvm::ICmpInst::ICMP_EQ;
    if (!throwsNullPointer(Br->getSuccessor(NullIsTrue ? 0 : 1)) ||
        hasAccessBelow(Test->getOperand(0), F.getParent()->getDataLayout())) {
      continue;
    }
    llvm::LLVMContext &Ctx = F.getContext();
    Br->setMetadata(llvm::LLVMContext::MD_make_implicit,
                    llvm::MDNode::get(Ctx, {}));
    Marked++;
  }
  return Marked;
}

// Lets the runtime find the list of accesses that LLVM writes for `M`.
//
// It is in the section .llvm_faultmaps, and linkers define symbols for the
// bounds of a section only when its name is a C identifier. So the module says
// where its part is, in a section with such a name: the distance to it and its
// size. LLVM fills subsection 0, thus the labels at the start of subsections 0
// and 1 enclose the list. The assembler and the linker know both numbers, and
// an executable needs no relocation for them at startup. The flag R keeps the
// sections when the linker removes unused ones. Numbered labels may be there
// more than once, as in a module that was linked from two.
//
// Mach-O programs find sections by any name.
inline void locateFaultMaps(llvm::Module &M) {
  auto &Options = llvm::cl::getRegisteredOptions();
  auto Option = Options.find("enable-implicit-null-checks");
  if (Option == Options.end() || !Option->second->getNumOccurrences() ||
      !llvm::Triple(M.getTargetTriple()).isOSBinFormatELF()) {
    return;
  }
  const llvm::StringRef Asm =
      ".pushsection .llvm_faultmaps,\"a\",@progbits\n"
      "1:\n"
      ".popsection\n"
      ".pushsection .llvm_faultmaps,1,\"a\",@progbits\n"
      "2:\n"
      ".popsection\n"
      ".pushsection scalanative_faultmaps,\"aR\",@progbits\n"
      ".balign 8\n"
      ".quad 1b - .\n"
      ".quad 2b - 1b\n"
      ".popsection";
  M.appendModuleInlineAsm(Asm);
}

}  // namespace helix

#endif  // SCALANATIVE_HELIX_IMPLICIT_NULL_H

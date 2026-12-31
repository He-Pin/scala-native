// SPDX-License-Identifier: Apache-2.0
//
// Copyright 2026 Scala Native Contributors
//
// Functions that native code calls: exported ones, and those behind a function
// pointer.
//
// They have no stack map. A walk over managed frames ends at such a function,
// and the stack from its frame on is scanned word by word. What that would miss
// are references in callee-saved registers, because the managed frames below,
// which may have saved these registers, are not scanned like that. So both kinds
// of them are kept in the frame of the function:
// - Registers of the native caller: the function saves all of them on entry.
// - Its own references: one that is needed behind a call has a copy in a stack
//   slot. A compressed reference is decoded in front of the call for that, as in
//   managed functions. An address that is only an integer behind a call has
//   none, unless the function turns it into a pointer itself.
//
// The code generator marks these functions with the garbage collector
// `helix-native-entry`. As it is not the one of managed functions, LLVM does not
// inline managed code into them, which would make them managed as well.

#ifndef SCALANATIVE_HELIX_NATIVE_ENTRY_H
#define SCALANATIVE_HELIX_NATIVE_ENTRY_H

#include "HelixLlvmCompat.h"

#include "llvm/ADT/STLExtras.h"
#include "llvm/ADT/SetVector.h"
#include "llvm/ADT/SmallVector.h"
#include "llvm/IR/IRBuilder.h"
#include "llvm/IR/InlineAsm.h"
#include "llvm/IR/InstIterator.h"
#include "llvm/IR/Instructions.h"
#include "llvm/IR/IntrinsicInst.h"
#include "llvm/IR/Module.h"
#include "llvm/Transforms/Utils/BasicBlockUtils.h"
#if __has_include("llvm/TargetParser/Triple.h")
#include "llvm/TargetParser/Triple.h"
#else
#include "llvm/ADT/Triple.h"
#endif

namespace helix {

class NativeEntries {
  static constexpr const char *kGC = "helix-native-entry";

  llvm::Module &M;
  llvm::SmallVector<llvm::Function *, 8> Functions;

  // The callee-saved registers but for the frame pointer.
  static const char *calleeSaved(const llvm::Triple &Target) {
    switch (Target.getArch()) {
    case llvm::Triple::x86_64:
      return Target.isOSWindows()
                 ? "~{rbx},~{rsi},~{rdi},~{r12},~{r13},~{r14},~{r15}"
                 : "~{rbx},~{r12},~{r13},~{r14},~{r15}";
    case llvm::Triple::x86: return "~{ebx},~{esi},~{edi}";
    case llvm::Triple::aarch64:
      return "~{x19},~{x20},~{x21},~{x22},~{x23},~{x24},~{x25},~{x26},~{x27},"
             "~{x28}";
    case llvm::Triple::arm:
      return "~{r4},~{r5},~{r6},~{r7},~{r8},~{r9},~{r10}";
    case llvm::Triple::thumb:
      return "~{r4},~{r5},~{r6},~{r8},~{r9},~{r10},~{r11}";
    case llvm::Triple::riscv32:
    case llvm::Triple::riscv64:
      return "~{x9},~{x18},~{x19},~{x20},~{x21},~{x22},~{x23},~{x24},~{x25},"
             "~{x26},~{x27}";
    default: return nullptr;
    }
  }

  static bool isCall(const llvm::Instruction &I) {
    return llvm::isa<llvm::CallBase>(I) && !llvm::isa<llvm::IntrinsicInst>(I);
  }

  static bool hasPointer(const llvm::Type *Ty) {
    return Ty->isPtrOrPtrVectorTy() ||
           (Ty->isAggregateType() &&
            llvm::any_of(Ty->subtypes(), hasPointer));
  }

  // Whether `V` is computed from pointers alone, which are kept themselves.
  static bool isDerived(const llvm::Value &V) {
    if (!llvm::isa<llvm::CastInst, llvm::GetElementPtrInst,
                   llvm::ExtractValueInst, llvm::FreezeInst>(V)) {
      return false;
    }
    return hasPointer(llvm::cast<llvm::Instruction>(V).getOperand(0)->getType());
  }

  // Whether `V` can hold the address of an object. A raw pointer can, too, and
  // an integer that is made into a pointer.
  static bool isReference(const llvm::Value &V) {
    if (llvm::isa<llvm::AllocaInst>(V)) return false;
    return (hasPointer(V.getType()) && !isDerived(V)) ||
           llvm::any_of(V.users(), [](const llvm::User *U) {
             return llvm::isa<llvm::IntToPtrInst>(U);
           });
  }

  // Whether a call may come between the definition of `V` and a use of it, or
  // of an address made from it.
  static bool isNeededBehindCall(const llvm::Value &V) {
    const auto *Def = llvm::dyn_cast<llvm::Instruction>(&V);
    const llvm::BasicBlock *BB =
        Def ? Def->getParent()
            : &llvm::cast<llvm::Argument>(V).getParent()->getEntryBlock();
    llvm::SmallSetVector<const llvm::Value *, 8> Same;
    Same.insert(&V);
    for (unsigned N = 0; N < Same.size(); N++) {
      for (const llvm::User *U : Same[N]->users()) {
        const auto *I = llvm::cast<llvm::Instruction>(U);
        if (I->getParent() != BB || llvm::isa<llvm::PHINode>(I)) return true;
        for (const llvm::Instruction *P = I->getPrevNode(); P && P != Def;
             P = P->getPrevNode()) {
          if (isCall(*P)) return true;
        }
        if (llvm::isa<llvm::CastInst, llvm::GetElementPtrInst,
                      llvm::BinaryOperator, llvm::SelectInst, llvm::FreezeInst,
                      llvm::InsertValueInst, llvm::ExtractValueInst>(I)) {
          Same.insert(I);
        }
      }
    }
    return false;
  }

  // Where `V` can be stored, or null if there is no such place.
  static llvm::Instruction *behind(llvm::Value &V, llvm::Instruction *Entry) {
    auto *Def = llvm::dyn_cast<llvm::Instruction>(&V);
    if (!Def) return Entry;
    if (auto *II = llvm::dyn_cast<llvm::InvokeInst>(Def)) {
      llvm::BasicBlock *Next = II->getNormalDest();
      if (!Next->getSinglePredecessor()) {
        Next = llvm::SplitEdge(II->getParent(), Next);
      }
      return &*Next->getFirstInsertionPt();
    }
    if (!llvm::isa<llvm::PHINode>(Def)) return Def->getNextNode();
    // A block of a catchswitch has no place. What reaches the variable has a
    // copy of its own.
    auto At = Def->getParent()->getFirstInsertionPt();
    return At == Def->getParent()->end() ? nullptr : &*At;
  }

  static void keepReferences(llvm::Function &F, llvm::Instruction *Entry) {
    llvm::SmallVector<llvm::Value *, 16> Kept;
    for (llvm::Argument &A : F.args()) {
      if (isReference(A) && isNeededBehindCall(A)) Kept.push_back(&A);
    }
    for (llvm::Instruction &I : llvm::instructions(F)) {
      if (isReference(I) && isNeededBehindCall(I)) Kept.push_back(&I);
    }
    for (llvm::Value *V : Kept) {
      llvm::Instruction *At = behind(*V, Entry);
      if (!At) continue;
      llvm::IRBuilder<> Slots(&F.getEntryBlock().front());
      llvm::AllocaInst *Slot = Slots.CreateAlloca(V->getType());
      llvm::IRBuilder<>(At).CreateStore(V, Slot, /*isVolatile=*/true);
    }
  }

public:
  // Finds the functions, and leaves them without a garbage collector.
  explicit NativeEntries(llvm::Module &M) : M(M) {
    for (llvm::Function &F : M) {
      if (F.isDeclaration() || !F.hasGC() || F.getGC() != kGC) continue;
      F.clearGC();
      if (llvm::any_of(llvm::instructions(F), isCall)) Functions.push_back(&F);
    }
  }

  bool contains(const llvm::Function &F) const {
    return llvm::is_contained(Functions, &F);
  }

  // Runs behind all steps that add references. Returns whether it changed the
  // module.
  bool run() {
    const char *Registers = calleeSaved(llvm::Triple(M.getTargetTriple()));
    for (llvm::Function *F : Functions) {
      llvm::Instruction *Entry =
          &*F->getEntryBlock().getFirstNonPHIOrDbgOrAlloca();
      keepReferences(*F, Entry);
      // A tail call would restore the registers first.
      for (llvm::Instruction &I : llvm::instructions(*F)) {
        auto *Call = llvm::dyn_cast<llvm::CallInst>(&I);
        if (Call && isCall(I)) {
          Call->setTailCallKind(llvm::CallInst::TCK_NoTail);
        }
      }
      if (!Registers) continue;
      auto *Ty = llvm::FunctionType::get(
          llvm::Type::getVoidTy(M.getContext()), false);
      llvm::IRBuilder<>(Entry)
          .CreateCall(Ty, llvm::InlineAsm::get(Ty, "", Registers,
                                               /*hasSideEffects=*/true))
          ->setDoesNotThrow();
      F->addFnAttr("frame-pointer", "all");
    }
    return !Functions.empty();
  }
};

} // namespace helix

#endif // SCALANATIVE_HELIX_NATIVE_ENTRY_H

// SPDX-License-Identifier: Apache-2.0
//
// Copyright 2026 Scala Native Contributors
//
// Uses what is known about an object because its allocation is in sight.
//
// The front-end optimizer removes the objects it can prove local. What is left
// for this step appears when LLVM inlines the callees that they were passed to:
//
//   * The length of an array is an argument of its allocation and never
//     changes, so a read of it is that argument. LLVM cannot know, the
//     allocator writes the field. The bounds checks of a small array that is
//     filled in place then fold.
//   * An object that is only written to, or compared with null, is not needed,
//     and neither are the writes and their barriers.
//
// An allocation either returns an object or throws because the memory is used
// up, which a program cannot rely on. A large array stays all the same, and so
// does one of unknown length: they are how a program would ask for that. The
// library checks the length of an array before it gets here.
//
// The step runs next to InstCombine, inside the inlining pipeline, so that a
// caller sees the shorter body. It needs the layout of an object, which the
// front end only puts on the declarations of the allocators in builds that
// allocate inline: not in debug mode, with LTO or for a library.
// `HELIX_SP_FRESH_FOLD=0` skips it.

#ifndef SCALANATIVE_HELIX_FRESH_OBJECTS_H
#define SCALANATIVE_HELIX_FRESH_OBJECTS_H

#include "llvm/ADT/SmallPtrSet.h"
#include "llvm/ADT/SmallVector.h"
#include "llvm/IR/Constants.h"
#include "llvm/IR/DataLayout.h"
#include "llvm/IR/Function.h"
#include "llvm/IR/IRBuilder.h"
#include "llvm/IR/Instructions.h"
#include "llvm/IR/IntrinsicInst.h"
#include "llvm/IR/Module.h"
#include "llvm/IR/ValueHandle.h"
#include "llvm/Transforms/Utils/Local.h"

namespace helix {

class FreshObjects {
public:
  static constexpr const char *kObjectName = "scalanative_GC_alloc_small";
  static constexpr const char *kArrayName = "scalanative_GC_alloc_array";
  // On the declarations of the allocators: the object starts with one 64-bit
  // word, and in an array the 32-bit length is next.
  static constexpr const char *kLayoutAttr = "helix-alloc-class-base";
  // The state of the collector, the address of the card table is a field of it.
  static constexpr const char *kStateName = "scalanative_GC_helix_state";

  explicit FreshObjects(llvm::Function &F)
      : F(F), DL(F.getParent()->getDataLayout()) {}

  unsigned LengthsFolded = 0;
  unsigned ObjectsRemoved = 0;
  bool CfgChanged = false;

  bool run() {
    // Removing one can take another along, when only that one referred to it
    // and LLVM knows that the allocator does nothing else.
    llvm::SmallVector<llvm::WeakTrackingVH, 16> Allocs;
    for (llvm::BasicBlock &BB : F) {
      for (llvm::Instruction &I : BB) {
        auto *CB = llvm::dyn_cast<llvm::CallBase>(&I);
        if (CB && isAllocator(CB)) Allocs.push_back(CB);
      }
    }
    // Back to front: an object that only a dead one refers to is dead too.
    for (llvm::WeakTrackingVH &Handle : llvm::reverse(Allocs)) {
      auto *Alloc = llvm::dyn_cast_or_null<llvm::CallBase>(Handle);
      if (!Alloc) continue;
      if (isArray(Alloc)) foldLength(Alloc);
      removeIfUnused(Alloc);
    }
    return LengthsFolded != 0 || ObjectsRemoved != 0;
  }

private:
  static constexpr int64_t kLengthOffset = 8;
  // A larger use graph is not worth the time, and it is hardly ever dead.
  static constexpr unsigned kMaxUses = 256;
  static constexpr uint64_t kMaxUnusedLength = 8192;
  // HELIX_CARD_SHIFT in HelixConstants.h.
  static constexpr uint64_t kCardShift = 9;

  llvm::Function &F;
  const llvm::DataLayout &DL;

  static const llvm::Function *callee(const llvm::CallBase *CB) {
    // The declaration returns another kind of pointer than the call.
    return llvm::dyn_cast<llvm::Function>(CB->getCalledOperand());
  }

  static bool isAllocator(const llvm::CallBase *CB) {
    const llvm::Function *Callee = callee(CB);
    return Callee && Callee->isDeclaration() && !CB->hasOperandBundles() &&
           Callee->hasFnAttribute(kLayoutAttr) &&
           (Callee->getName() == kObjectName ||
            (Callee->getName() == kArrayName && CB->arg_size() == 3 &&
             CB->getArgOperand(1)->getType()->isIntegerTy(64)));
  }

  static bool isArray(const llvm::CallBase *Alloc) {
    return callee(Alloc)->getName() == kArrayName;
  }

  static bool isAddressStep(const llvm::User *U) {
    return llvm::isa<llvm::GetElementPtrInst>(U) ||
           llvm::isa<llvm::BitCastInst>(U) ||
           llvm::isa<llvm::AddrSpaceCastInst>(U);
  }

  void foldLength(llvm::CallBase *Array) {
    llvm::SmallVector<std::pair<llvm::Instruction *, int64_t>, 16> Work;
    llvm::SmallVector<llvm::LoadInst *, 8> Reads;
    Work.push_back({Array, 0});
    while (!Work.empty()) {
      auto [Address, Offset] = Work.pop_back_val();
      for (llvm::User *U : Address->users()) {
        if (auto *Read = llvm::dyn_cast<llvm::LoadInst>(U)) {
          if (Offset == kLengthOffset && Read->getType()->isIntegerTy(32) &&
              !Read->isVolatile())
            Reads.push_back(Read);
          continue;
        }
        // The operand of a one-operand step, and the base of a GEP: the array
        // cannot be an index, that takes an integer.
        if (!isAddressStep(U)) continue;
        int64_t Next = Offset;
        if (auto *Gep = llvm::dyn_cast<llvm::GetElementPtrInst>(U)) {
          llvm::APInt Step(DL.getIndexTypeSizeInBits(Gep->getType()), 0);
          if (Gep->getType()->isVectorTy() ||
              !Gep->accumulateConstantOffset(DL, Step))
            continue;
          Next += Step.getSExtValue();
        }
        Work.push_back({llvm::cast<llvm::Instruction>(U), Next});
      }
    }
    if (Reads.empty()) return;

    llvm::Value *Length = Array->getArgOperand(1);
    for (llvm::LoadInst *Read : Reads) {
      // The argument is defined wherever the array is.
      llvm::IRBuilder<> B(Read);
      Read->replaceAllUsesWith(B.CreateTrunc(Length, Read->getType()));
      Read->eraseFromParent();
      LengthsFolded++;
    }
  }

  // The byte of the card table that a write to the object marks, and nothing
  // else: `store i8 1, (table + (ptrtoint(slot) >> 9))` where `table` was read
  // from the state of the collector. Collects the steps.
  bool onlyMarksCards(llvm::Instruction *Step, bool Shifted,
                      llvm::SmallVectorImpl<llvm::Instruction *> &Dead,
                      llvm::SmallPtrSetImpl<llvm::Instruction *> &Seen) const {
    for (llvm::User *U : Step->users()) {
      auto *I = llvm::cast<llvm::Instruction>(U);
      if (auto *Mark = llvm::dyn_cast<llvm::StoreInst>(I)) {
        if (!Shifted || !llvm::isa<llvm::GetElementPtrInst>(Step) ||
            Mark->isVolatile() || !isConstant(Mark->getValueOperand(), 1) ||
            !Mark->getValueOperand()->getType()->isIntegerTy(8))
          return false;
        if (Seen.insert(I).second) Dead.push_back(I);
        continue;
      }
      bool Shift = !Shifted && I->getOpcode() == llvm::Instruction::LShr &&
                   I->getOperand(0) == Step &&
                   isConstant(I->getOperand(1), kCardShift);
      auto *Gep = llvm::dyn_cast<llvm::GetElementPtrInst>(I);
      bool Index = Shifted && Gep && Gep->getNumIndices() == 1 &&
                   isReadFromState(Gep->getPointerOperand()) &&
                   Gep->getSourceElementType()->isIntegerTy(8) &&
                   Step->getOpcode() == llvm::Instruction::LShr;
      if (!Shift && !Index) return false;
      if (!Seen.insert(I).second) continue;
      if (!onlyMarksCards(I, /*Shifted=*/true, Dead, Seen)) return false;
      Dead.push_back(I);
    }
    return true;
  }

  bool isReadFromState(const llvm::Value *V) const {
    auto *Read = llvm::dyn_cast<llvm::LoadInst>(V);
    if (!Read) return false;
    llvm::APInt Offset(
        DL.getIndexTypeSizeInBits(Read->getPointerOperand()->getType()), 0);
    auto *State = llvm::dyn_cast<llvm::GlobalVariable>(
        Read->getPointerOperand()->stripAndAccumulateConstantOffsets(
            DL, Offset, /*AllowNonInbounds=*/true));
    return State && State->getName() == kStateName;
  }

  static bool isConstant(const llvm::Value *V, uint64_t Wanted) {
    auto *C = llvm::dyn_cast<llvm::ConstantInt>(V);
    return C && C->getValue() == Wanted;
  }

  static bool isNullTest(const llvm::ICmpInst *Test) {
    return Test->isEquality() &&
           (llvm::isa<llvm::ConstantPointerNull>(Test->getOperand(0)) ||
            llvm::isa<llvm::ConstantPointerNull>(Test->getOperand(1)));
  }

  static bool isPreWriteBarrier(const llvm::CallBase *CB,
                                const llvm::Value *Address) {
    const llvm::Function *Callee = callee(CB);
    return Callee && llvm::isa<llvm::CallInst>(CB) && CB->arg_size() == 1 &&
           CB->getArgOperand(0) == Address && !CB->hasOperandBundles() &&
           CB->use_empty() &&
           (Callee->getName() == "scalanative_GC_helix_satb_barrier" ||
            Callee->getName() == "scalanative_GC_helix_satb_barrier_wide");
  }

  void removeIfUnused(llvm::CallBase *Alloc) {
    if (isArray(Alloc)) {
      auto *Length = llvm::dyn_cast<llvm::ConstantInt>(Alloc->getArgOperand(1));
      if (!Length || Length->getValue().ugt(kMaxUnusedLength)) return;
    }
    llvm::SmallVector<llvm::Instruction *, 16> Work{Alloc};
    // Every instruction is behind the ones that use it.
    llvm::SmallVector<llvm::Instruction *, 16> Addresses;
    llvm::SmallVector<llvm::Instruction *, 16> Dead;
    llvm::SmallVector<llvm::ICmpInst *, 4> NullTests;
    llvm::SmallPtrSet<llvm::Instruction *, 32> Seen;
    unsigned Uses = 0;
    while (!Work.empty()) {
      llvm::Instruction *Address = Work.pop_back_val();
      for (llvm::User *U : Address->users()) {
        if (++Uses > kMaxUses) return;
        auto *I = llvm::cast<llvm::Instruction>(U);
        if (isAddressStep(I)) {
          if (Seen.insert(I).second) {
            Addresses.push_back(I);
            Work.push_back(I);
          }
          continue;
        }
        if (auto *Write = llvm::dyn_cast<llvm::StoreInst>(I)) {
          if (Write->getValueOperand() == Address || Write->isVolatile())
            return;
          if (Seen.insert(I).second) Dead.push_back(I);
          continue;
        }
        if (auto *Test = llvm::dyn_cast<llvm::ICmpInst>(I)) {
          if (!isNullTest(Test)) return;
          if (Seen.insert(I).second) NullTests.push_back(Test);
          continue;
        }
        if (auto *Bits = llvm::dyn_cast<llvm::PtrToIntInst>(I)) {
          if (!Seen.insert(I).second) continue;
          if (!onlyMarksCards(Bits, /*Shifted=*/false, Dead, Seen)) return;
          Dead.push_back(I);
          continue;
        }
        if (auto *CB = llvm::dyn_cast<llvm::CallBase>(I)) {
          auto *Fill = llvm::dyn_cast<llvm::MemIntrinsic>(I);
          if (Fill && !Fill->isVolatile() && Fill->getRawDest() == Address &&
              Fill->getArgOperand(1) != Address) {
            if (Seen.insert(I).second) Dead.push_back(I);
            continue;
          }
          if (!Fill && isPreWriteBarrier(CB, Address)) {
            if (Seen.insert(I).second) Dead.push_back(I);
            continue;
          }
        }
        return;
      }
    }

    for (llvm::ICmpInst *Test : NullTests) {
      Test->replaceAllUsesWith(llvm::ConstantInt::getBool(
          Test->getType(), Test->getPredicate() == llvm::ICmpInst::ICMP_NE));
      Test->eraseFromParent();
    }
    llvm::SmallVector<llvm::WeakTrackingVH, 8> Written;
    for (llvm::Instruction *I : Dead) {
      if (auto *Write = llvm::dyn_cast<llvm::StoreInst>(I))
        Written.push_back(Write->getValueOperand());
      I->eraseFromParent();
    }
    for (llvm::Instruction *I : llvm::reverse(Addresses)) I->eraseFromParent();
    if (auto *Invoke = llvm::dyn_cast<llvm::InvokeInst>(Alloc)) {
      llvm::BasicBlock *BB = Invoke->getParent();
      Invoke->getUnwindDest()->removePredecessor(BB);
      llvm::IRBuilder<>(Invoke).CreateBr(Invoke->getNormalDest());
      CfgChanged = true;
    }
    Alloc->eraseFromParent();
    // The encoding of a reference that was written is a use of that object.
    llvm::RecursivelyDeleteTriviallyDeadInstructionsPermissive(Written);
    ObjectsRemoved++;
  }
};

} // namespace helix

#endif // SCALANATIVE_HELIX_FRESH_OBJECTS_H

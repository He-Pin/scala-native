// SPDX-License-Identifier: Apache-2.0
//
// Copyright 2026 Scala Native Contributors
//
// Loops that load references: no load barrier while no object moves.
//
// A load barrier tests a flag of the runtime first and does nothing else
// unless the collector is moving objects. In a small loop that test, and the
// two ways it leaves in the body, cost as much as the loop does. The runtime
// sets the flag only while all threads are stopped, so between two safepoints
// it can go from set to clear but never the other way. A loop without a
// safepoint can ask once, in front of it:
//
//     preheader -- flag clear --> loop without load barriers -+-> exit
//         |                                                   |
//         +------- flag set ----> loop as it was -------------+
//
// The loop poll step makes such loops: it moves the poll of a loop out to a
// loop around it that takes a chunk of iterations at a time. The test then
// belongs to the chunk. While objects move, a load may have to copy one, so
// the chunk ends after one iteration and the thread polls as often as if the
// step was not there. Only a loop of no more than four iterations has no poll.
//
// The poll of a loop is not always the last thing an iteration does. What an
// iteration loads behind it, for the next one, would be loaded in front of the
// poll once that has moved out, and be out of date behind it. See `Carried`.
//
// What is found out in front of the loop stays right in it. A test that said
// "clear" does so until the next safepoint. One that said "set" takes the
// barrier although that is no longer needed, which is harmless.
//
// LLVM does not move the tests by itself, because a write to the heap or the
// card table could change the flag for all it knows. This step does, and then
// has the loop unswitched, which LLVM declines for a large one.
// `HELIX_SP_BARRIER_LOOPS=0` skips it and leaves the poll of a loop with
// barriers in the loop.

#ifndef SCALANATIVE_HELIX_BARRIER_LOOPS_H
#define SCALANATIVE_HELIX_BARRIER_LOOPS_H

#include "HelixLlvmCompat.h"

#include "llvm/ADT/ArrayRef.h"
#include "llvm/ADT/STLExtras.h"
#include "llvm/ADT/SmallPtrSet.h"
#include "llvm/ADT/SmallVector.h"
#include "llvm/Analysis/LoopAnalysisManager.h"
#include "llvm/Analysis/LoopInfo.h"
#include "llvm/Analysis/ScalarEvolution.h"
#include "llvm/Analysis/ValueTracking.h"
#include "llvm/IR/CFG.h"
#include "llvm/IR/Dominators.h"
#include "llvm/IR/IRBuilder.h"
#include "llvm/IR/Instructions.h"
#include "llvm/IR/IntrinsicInst.h"
#include "llvm/IR/Module.h"
#include "llvm/IR/PassManager.h"
#include "llvm/Transforms/Scalar/LoopPassManager.h"
#include "llvm/Transforms/Scalar/SimpleLoopUnswitch.h"

#include <atomic>
#include <optional>

namespace helix {

// The flag is the first byte of the state record of the runtime.
inline constexpr const char *kMovingFlagName = "scalanative_GC_helix_state";

// On the calls that turn a reference into 32 bits.
inline constexpr const char *kLateEncodeAttr = "helix-late-encode";
// On the calls that turn them back.
inline constexpr const char *kLateDecodeAttr = "helix-late-decode";

inline bool isLoadBarrier(const llvm::Function *Callee) {
  return Callee &&
         Callee->getName().starts_with("scalanative_GC_helix_load_barrier");
}

inline bool isSatbBarrier(const llvm::Function *Callee) {
  return Callee && Callee->getName().starts_with("scalanative_GC_helix_satb_");
}

inline bool isMovingFlagLoad(const llvm::Value *V) {
  const auto *LI = llvm::dyn_cast<llvm::LoadInst>(V);
  return LI && LI->getType()->isIntegerTy(8) &&
         LI->getPointerOperand()->stripPointerCasts()->getName() ==
             kMovingFlagName;
}

inline bool isStateLoad(const llvm::Value *V) {
  const auto *LI = llvm::dyn_cast<llvm::LoadInst>(V);
  if (!LI) return false;
  const llvm::Value *Base = llvm::getUnderlyingObject(LI->getPointerOperand());
  return llvm::isa<llvm::GlobalValue>(Base) &&
         Base->getName() == kMovingFlagName;
}

// Reads the flag at the insertion point of `B`.
inline llvm::Value *readMovingFlag(llvm::IRBuilder<> &B, llvm::Module &M,
                                   const llvm::MDNode *Tbaa) {
  llvm::LoadInst *LI = B.CreateLoad(
      B.getInt8Ty(), M.getNamedValue(kMovingFlagName), "helix.moving");
  LI->setMetadata(llvm::LLVMContext::MD_tbaa,
                  const_cast<llvm::MDNode *>(Tbaa));
  return LI;
}

// Looks at what an iteration hands to the next one, when its polls are to move
// behind its end. A value from behind the poll then lives across it.
class Carried {
public:
  // Values of the header that are fields of the state record and nothing else.
  // They are to be read again behind the poll.
  llvm::SmallVector<llvm::PHINode *, 2> StateFields;

  // Whether the polls can move. A flag of the collector, or a reference that
  // has not been through its barrier, must not live across a poll. A 32-bit
  // number can be a reference. The barrier can be behind the loop.
  bool run(const llvm::Loop &L, llvm::ArrayRef<llvm::CallInst *> Polls,
           bool Barriers) {
    using namespace llvm;
    const BasicBlock *H = L.getHeader(), *T = L.getLoopLatch();
    if (!findBehind(L, Polls) || keepsAddress(L)) return false;
    const bool ReadsState =
        any_of(Behind, [](const Instruction *I) { return isStateLoad(I); });

    for (PHINode &PN : const_cast<BasicBlock *>(H)->phis()) {
      const Value *Next = PN.getIncomingValueForBlock(T);
      if (isBehind(Next) && isStateLoad(Next) &&
          isa<Constant>(cast<LoadInst>(Next)->getPointerOperand())) {
        StateFields.push_back(&PN);
      } else if (!isUpToDate(Next) &&
                 (Barriers || ReadsState || !isPlainNumber(PN))) {
        return false;
      }
    }
    return true;
  }

  // Whether `L`, in LCSSA form, makes numbers from addresses of objects and
  // keeps them for the next iteration or for what follows. With the loop there
  // twice, two of them would meet in one value, and the steps that follow could
  // not tell which object it belongs to.
  static bool keepsAddress(const llvm::Loop &L) {
    using namespace llvm;
    const auto Keeps = [&](const BasicBlock &BB) {
      return any_of(BB.phis(), [&](const PHINode &PN) {
        return any_of(PN.incoming_values(),
                      [&](const Value *V) { return isAddress(V, L); });
      });
    };
    SmallVector<BasicBlock *, 4> Exits;
    L.getUniqueExitBlocks(Exits);
    return Keeps(*L.getHeader()) ||
           any_of(Exits, [&](const BasicBlock *BB) { return Keeps(*BB); });
  }

private:
  llvm::SmallPtrSet<const llvm::Instruction *, 32> Behind;

  bool isBehind(const llvm::Value *V) const {
    const auto *I = llvm::dyn_cast<llvm::Instruction>(V);
    return I && Behind.contains(I);
  }

  // Goes back from the end of the iteration to the last polls. Fails if a way
  // through the loop has none.
  bool findBehind(const llvm::Loop &L, llvm::ArrayRef<llvm::CallInst *> Polls) {
    using namespace llvm;
    SmallVector<const BasicBlock *, 8> Work{L.getLoopLatch()};
    SmallPtrSet<const BasicBlock *, 8> Seen{L.getLoopLatch()};
    while (!Work.empty()) {
      const BasicBlock *BB = Work.pop_back_val();
      bool Polled = false;
      for (const Instruction &I : reverse(*BB)) {
        Polled = is_contained(Polls, &I);
        if (Polled) break;
        Behind.insert(&I);
      }
      if (Polled) continue;
      if (BB == L.getHeader()) return false;
      for (const BasicBlock *Pred : predecessors(BB)) {
        if (Seen.insert(Pred).second) Work.push_back(Pred);
      }
    }
    return true;
  }

  bool isUpToDate(const llvm::Value *V) const {
    using namespace llvm;
    SmallVector<const Value *, 8> Work{V};
    SmallPtrSet<const Value *, 8> Seen;
    while (!Work.empty()) {
      const Value *Next = Work.pop_back_val();
      if (!isBehind(Next) || !Seen.insert(Next).second) continue;
      const auto *I = cast<Instruction>(Next);
      if (const auto *CB = dyn_cast<CallBase>(I);
          CB && isLoadBarrier(CB->getCalledFunction())) {
        // Its result is as good behind a poll as in front of it.
        continue;
      }
      if (I->mayReadFromMemory()) {
        if (I->hasMetadata(LLVMContext::MD_invariant_load) ||
            (isa<LoadInst>(I) && I->getType()->isFloatingPointTy())) {
          continue;
        }
        return false;
      }
      // The way to a join can go by a flag.
      const auto *PN = dyn_cast<PHINode>(I);
      if (PN && !PN->hasConstantValue()) return false;
      append_range(Work, I->operands());
    }
    return true;
  }

  // Whether nothing makes an address from `PN`.
  static bool isPlainNumber(const llvm::PHINode &PN) {
    using namespace llvm;
    if (!PN.getType()->isIntegerTy()) return false;
    SmallVector<const Value *, 8> Work{&PN};
    SmallPtrSet<const Value *, 16> Seen{&PN};
    while (!Work.empty()) {
      for (const User *U : Work.pop_back_val()->users()) {
        const auto *I = dyn_cast<Instruction>(U);
        if (!I || isa<IntToPtrInst>(I)) return false;
        // Two references can be compared as they are.
        if (const auto *C = dyn_cast<ICmpInst>(I);
            C && C->isEquality() && !isa<Constant>(C->getOperand(1))) {
          return false;
        }
        if (I->getOpcode() == Instruction::Xor &&
            !isa<Constant>(I->getOperand(1))) {
          return false;
        }
        if (const auto *GEP = dyn_cast<GetElementPtrInst>(I);
            GEP && isa<ConstantPointerNull>(GEP->getPointerOperand())) {
          return false;
        }
        // Used up there. A reference is stored as 32 bits.
        if (isa<CmpInst>(I) || isa<GetElementPtrInst>(I) ||
            isa<ReturnInst>(I) || isa<SwitchInst>(I) ||
            (isa<StoreInst>(I) &&
             !I->getOperand(0)->getType()->isIntegerTy(32))) {
          continue;
        }
        if (!isa<BinaryOperator>(I) && !isa<CastInst>(I) && !isa<PHINode>(I) &&
            !isa<SelectInst>(I) && !isa<FreezeInst>(I)) {
          return false;
        }
        if (Seen.insert(I).second) Work.push_back(I);
        if (Seen.size() > 64) return false;
      }
    }
    return true;
  }

  // Whether the loop makes `V` from the address of an object, as a number or as
  // the sum of an address and a number.
  static bool isAddress(const llvm::Value *V, const llvm::Loop &L) {
    using namespace llvm;
    SmallVector<const Value *, 8> Work{V};
    SmallPtrSet<const Value *, 8> Seen;
    while (!Work.empty()) {
      const auto *I = dyn_cast<Instruction>(Work.pop_back_val());
      if (!I || !L.contains(I) || !Seen.insert(I).second) continue;
      if (isa<PtrToIntInst>(I)) return true;
      if (const auto *CB = dyn_cast<CallBase>(I)) {
        const Function *Callee = CB->getCalledFunction();
        if (Callee && Callee->hasFnAttribute(kLateEncodeAttr)) return true;
        if (isLoadBarrier(Callee)) continue;
      }
      if (isa<LoadInst>(I) || isa<CmpInst>(I)) continue;
      if (const auto *GEP = dyn_cast<GetElementPtrInst>(I);
          GEP && isa<AddrSpaceCastInst>(GEP->getPointerOperand())) {
        return true;
      }
      append_range(Work, I->operands());
    }
    return false;
  }
};

// Whether the loop runs to an end that is known before it starts, or throws.
// Whole programs gained nothing from a second copy of the other loops: a search
// that can stop at any element is often left after a few steps.
inline bool endIsKnown(const llvm::Loop &L, llvm::ScalarEvolution &SE) {
  using namespace llvm;
  SmallVector<BasicBlock *, 4> Exiting;
  L.getExitingBlocks(Exiting);
  bool Known = false;
  for (BasicBlock *BB : Exiting) {
    if (!isa<SCEVCouldNotCompute>(SE.getExitCount(&L, BB))) {
      Known = true;
      continue;
    }
    for (const BasicBlock *End : successors(BB)) {
      if (L.contains(End)) continue;
      for (unsigned N = 0; N != 3 && End->getSingleSuccessor(); ++N) {
        End = End->getSingleSuccessor();
      }
      if (!isa<UnreachableInst>(End->getTerminator())) return false;
    }
  }
  return Known;
}

// Makes the two loops of one that reads the flag.
class BarrierLoops {
public:
  // How far in front of the loop to look for a load of the flag.
  static constexpr unsigned kMaxBlocksBack = 4;

  // Leaves one test of the flag in front of `L`, which has no safepoint.
  // Returns whether branches of the loop go by it.
  static bool hoistTests(llvm::Loop &L, llvm::ScalarEvolution &SE,
                         bool &Changed) {
    using namespace llvm;
    BasicBlock *Pre = L.getLoopPreheader();
    if (!Pre) return false;
    SmallVector<ICmpInst *, 4> Tests;
    for (BasicBlock *BB : L.blocks()) {
      for (Instruction &I : *BB) {
        auto *Cmp = dyn_cast<ICmpInst>(&I);
        if (Cmp && isMovingFlag(Cmp->getOperand(0)) &&
            isa<Constant>(Cmp->getOperand(1))) {
          Tests.push_back(Cmp);
        }
      }
    }

    Value *Flag = nullptr;
    for (ICmpInst *Cmp : Tests) {
      if (!Flag) Flag = flagBefore(*Pre, *Cmp);
      auto *Old = cast<Instruction>(Cmp->getOperand(0));
      Value *New = testInFrontOf(*Pre, *Flag, *Cmp);
      SE.forgetValue(Cmp);
      Cmp->replaceAllUsesWith(New);
      Changed = true;
      Cmp->eraseFromParent();
      if (Old->use_empty() && L.contains(Old)) {
        SE.forgetValue(Old);
        Old->eraseFromParent();
      }
    }

    for (BasicBlock *BB : L.blocks()) {
      auto *Br = dyn_cast<BranchInst>(BB->getTerminator());
      if (Br && Br->isConditional() &&
          Br->getSuccessor(0) != Br->getSuccessor(1) &&
          L.isLoopInvariant(Br->getCondition()) &&
          movesIf(Br->getCondition())) {
        return true;
      }
    }
    return false;
  }

  // Behind a branch on the flag, a choice between two values by the flag is
  // made: the count that a chunk starts with becomes a constant in both loops.
  static bool foldChoices(llvm::Function &F, llvm::DominatorTree &DT) {
    using namespace llvm;
    bool Changed = false;
    for (BasicBlock &BB : F) {
      auto *Br = dyn_cast<BranchInst>(BB.getTerminator());
      if (!Br || !Br->isConditional() ||
          Br->getSuccessor(0) == Br->getSuccessor(1)) {
        continue;
      }
      std::optional<FlagTest> Way = movesIf(Br->getCondition());
      if (!Way) continue;
      for (Instruction &I : BB) {
        auto *Sel = dyn_cast<SelectInst>(&I);
        if (!Sel) continue;
        std::optional<FlagTest> Pick = movesIf(Sel->getCondition());
        if (!Pick || Pick->Flag != Way->Flag) continue;
        for (unsigned S = 0; S != 2; ++S) {
          BasicBlockEdge Edge(&BB, Br->getSuccessor(S));
          const bool Moves = (S == 0) == Way->WhenTrue;
          Value *New = Moves == Pick->WhenTrue ? Sel->getTrueValue()
                                               : Sel->getFalseValue();
          Sel->replaceUsesWithIf(New, [&](Use &U) {
            const bool Behind = DT.dominates(Edge, U);
            Changed |= Behind;
            return Behind;
          });
        }
      }
    }
    return Changed;
  }

private:
  struct FlagTest {
    const llvm::Value *Flag;
    bool WhenTrue; // the test holds while objects move
  };

  static const llvm::Value *thaw(const llvm::Value *V) {
    while (const auto *Fr = llvm::dyn_cast<llvm::FreezeInst>(V)) {
      V = Fr->getOperand(0);
    }
    return V;
  }

  // A load of the flag, or several that other passes have joined.
  static bool isMovingFlag(const llvm::Value *V) {
    const auto *PN = llvm::dyn_cast<llvm::PHINode>(V);
    if (!PN) return isMovingFlagLoad(V);
    return llvm::all_of(PN->incoming_values(), [](const llvm::Use &U) {
      return isMovingFlagLoad(U.get());
    });
  }

  static std::optional<FlagTest> movesIf(const llvm::Value *Cond) {
    using namespace llvm;
    const auto *Cmp = dyn_cast<ICmpInst>(thaw(Cond));
    if (!Cmp || !Cmp->isEquality()) return std::nullopt;
    const auto *C = dyn_cast<ConstantInt>(Cmp->getOperand(1));
    const Value *Flag = thaw(Cmp->getOperand(0));
    if (!C || !C->isZero() || !isMovingFlag(Flag)) return std::nullopt;
    return FlagTest{Flag, Cmp->getPredicate() == ICmpInst::ICMP_NE};
  }

  // A value of the flag that was read in front of the loop with no call since,
  // or a new one.
  static llvm::Value *flagBefore(llvm::BasicBlock &Pre,
                                 const llvm::ICmpInst &Cmp) {
    using namespace llvm;
    BasicBlock *BB = &Pre;
    for (unsigned N = 0; BB && N != kMaxBlocksBack; ++N) {
      for (Instruction &I : reverse(*BB)) {
        if (isMovingFlagLoad(&I)) return &I;
        if (isa<CallBase>(I) && !isa<IntrinsicInst>(I)) {
          BB = nullptr;
          break;
        }
      }
      if (BB) BB = BB->getSinglePredecessor();
    }
    const Value *Old = Cmp.getOperand(0);
    if (const auto *PN = dyn_cast<PHINode>(Old)) Old = PN->getIncomingValue(0);
    IRBuilder<> B(Pre.getTerminator());
    return readMovingFlag(
        B, *Pre.getModule(),
        cast<LoadInst>(Old)->getMetadata(LLVMContext::MD_tbaa));
  }

  static llvm::Value *testInFrontOf(llvm::BasicBlock &Pre, llvm::Value &Flag,
                                    const llvm::ICmpInst &Cmp) {
    using namespace llvm;
    const auto *Def = cast<Instruction>(&Flag);
    for (User *U : Flag.users()) {
      auto *C = dyn_cast<ICmpInst>(U);
      if (C && C->getParent() == Def->getParent() &&
          C->getOperand(0) == &Flag && C->getOperand(1) == Cmp.getOperand(1) &&
          C->getPredicate() == Cmp.getPredicate()) {
        return C;
      }
    }
    IRBuilder<> B(Pre.getContext());
    B.SetInsertPoint(const_cast<BasicBlock *>(Def->getParent()),
                     std::next(const_cast<Instruction *>(Def)->getIterator()));
    return B.CreateICmp(Cmp.getPredicate(), &Flag, Cmp.getOperand(1),
                        "helix.moves");
  }
};

struct BarrierLoopPass : public llvm::PassInfoMixin<BarrierLoopPass> {
  bool (*HasNoSafepoint)(const llvm::Loop &);
  std::atomic<unsigned> *Count;

  BarrierLoopPass(bool (*HasNoSafepoint)(const llvm::Loop &),
                  std::atomic<unsigned> &Count)
      : HasNoSafepoint(HasNoSafepoint), Count(&Count) {}

  llvm::PreservedAnalyses run(llvm::Loop &L, llvm::LoopAnalysisManager &AM,
                              llvm::LoopStandardAnalysisResults &AR,
                              llvm::LPMUpdater &U) {
    using namespace llvm;
    if (!L.isInnermost() || !HasNoSafepoint(L) || Carried::keepsAddress(L)) {
      return PreservedAnalyses::all();
    }
    bool Changed = false;
    if (BarrierLoops::hoistTests(L, AR.SE, Changed)) {
      PreservedAnalyses PA =
          SimpleLoopUnswitchPass(/*NonTrivial=*/true).run(L, AM, AR, U);
      if (!PA.areAllPreserved()) {
        ++*Count;
        return PA;
      }
    }
    return Changed ? getLoopPassPreservedAnalyses() : PreservedAnalyses::all();
  }
};

struct BarrierChoicePass : public llvm::PassInfoMixin<BarrierChoicePass> {
  llvm::PreservedAnalyses run(llvm::Function &F,
                              llvm::FunctionAnalysisManager &FAM) {
    using namespace llvm;
    auto &DT = FAM.getResult<DominatorTreeAnalysis>(F);
    if (!BarrierLoops::foldChoices(F, DT)) return PreservedAnalyses::all();
    PreservedAnalyses PA;
    PA.preserveSet<CFGAnalyses>();
    return PA;
  }
};

} // namespace helix

#endif // SCALANATIVE_HELIX_BARRIER_LOOPS_H

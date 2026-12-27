// SPDX-License-Identifier: Apache-2.0
//
// Copyright 2026 Scala Native Contributors
//
// Takes the bounds checks out of small loops.
//
// A loop over a part of an array, or over two arrays, checks each index:
// nothing tells the compiler that the bound of the loop fits the arrays. Every
// check is an exit of the loop, and a loop with more than one exit is not
// vectorized. The index mostly runs in even steps, though, so one can tell
// before the loop in which iteration a check would fail first, and how many
// iterations there are at most:
//
//     preheader -- no check can fail --> loop without the checks -+-> exit
//         |                                                       |
//         +------- one might ----------> loop as it was ----------+
//
// A loop over two arrays loads the length of the second one only after the
// check of the first. Once that check is gone each run of the loop loads it,
// so it can be loaded ahead of the loop, and the check of the second array is
// looked at in the same way. It adds one more way to the loop as it was.
//
// The second loop throws what the program has to throw, after the same writes.
// It is not optimized further, it runs before an exception or when the loop
// stops for another reason before the check would fail.
//
// Only innermost loops without a safepoint are looked at, whose last block
// tests for the end, and of their checks those that every iteration makes. An
// exit is a check if it leads to nothing but an exception.
//
// `HELIX_SP_RANGE_CHECKS=0` skips the step.

#ifndef SCALANATIVE_HELIX_RANGE_CHECKS_H
#define SCALANATIVE_HELIX_RANGE_CHECKS_H

#include "HelixLlvmCompat.h"

#include "llvm/ADT/SetVector.h"
#include "llvm/ADT/SmallVector.h"
#include "llvm/Analysis/LoopInfo.h"
#include "llvm/Analysis/ScalarEvolution.h"
#include "llvm/Analysis/ScalarEvolutionExpressions.h"
#include "llvm/Analysis/TargetTransformInfo.h"
#include "llvm/Analysis/ValueTracking.h"
#include "llvm/Config/llvm-config.h"
#include "llvm/IR/Dominators.h"
#include "llvm/IR/IRBuilder.h"
#include "llvm/IR/Instructions.h"
#include "llvm/IR/IntrinsicInst.h"
#include "llvm/IR/MDBuilder.h"
#include "llvm/Transforms/Utils/BasicBlockUtils.h"
#include "llvm/Transforms/Utils/Cloning.h"
#include "llvm/Transforms/Utils/LoopUtils.h"
#include "llvm/Transforms/Utils/ScalarEvolutionExpander.h"

namespace helix {

class RangeChecks {
public:
  // Larger loops gain little from a check less, and would be there twice.
  static constexpr unsigned kMaxLoopSize = 96;
  static constexpr unsigned kExpansionBudget = 24;
  static constexpr unsigned kMaxRounds = 4;
  // Metadata of a loop that is not to be looked at again.
  static constexpr const char *kDone = "helix.loop.checked";

  RangeChecks(llvm::LoopInfo &LI, llvm::DominatorTree &DT,
              llvm::ScalarEvolution &SE, llvm::TargetTransformInfo &TTI)
      : LI(LI), DT(DT), SE(SE), TTI(TTI) {}

  // A cheap look, for a function whose loops are not in their usual form yet.
  static bool isCandidate(const llvm::Loop &L) {
    if (!isSmall(L) || findStringMetadataForLoop(&L, kDone)) return false;
    for (const llvm::BasicBlock *BB : L.blocks()) {
      for (const llvm::BasicBlock *Next : llvm::successors(BB)) {
        if (!L.contains(Next) && onlyThrows(Next)) return true;
      }
    }
    return false;
  }

  // Returns whether `L` changed. `L` must be in loop-closed SSA form.
  bool run(llvm::Loop &L) {
    llvm::Loop *Checked = nullptr;
    unsigned Round = 0;
    while (Round < kMaxRounds && removeChecks(L, Checked)) {
      ++Round;
      if (!hoistInvariantLoads(L)) break;
    }
    return Round != 0;
  }

  unsigned ChecksRemoved = 0;
  unsigned LoopsCopied = 0;

private:
  // Holds before the loop: `LHS Pred RHS`.
  struct Test {
    llvm::CmpInst::Predicate Pred;
    const llvm::SCEV *LHS;
    const llvm::SCEV *RHS;
  };

  llvm::LoopInfo &LI;
  llvm::DominatorTree &DT;
  llvm::ScalarEvolution &SE;
  llvm::TargetTransformInfo &TTI;

  // Removes the checks of which one can tell before the loop that they hold.
  // `Checked` is the loop as it was, once there is one.
  bool removeChecks(llvm::Loop &L, llvm::Loop *&Checked) {
    using namespace llvm;
    BasicBlock *Preheader = L.getLoopPreheader();
    BasicBlock *Latch = L.getLoopLatch();
    // A loop that handles an exception goes when what throws it does.
    if (!Preheader || !Latch || !L.isLoopExiting(Latch) || !isCandidate(L) ||
        !DT.isReachableFromEntry(Preheader)) {
      return false;
    }
    const SCEV *Iterations = SE.getExitCount(&L, Latch);
    if (isa<SCEVCouldNotCompute>(Iterations) || !isUsable(Iterations)) {
      return false;
    }

    SmallVector<Test, 8> Tests;
    SmallVector<std::pair<Value *, bool>, 4> Flags; // and whether true exits
    SmallVector<BranchInst *, 4> Removed;
    Instruction *At = Preheader->getTerminator();
    SCEVExpander Expander(SE,
#if LLVM_VERSION_MAJOR < 22
                          L.getHeader()->getModule()->getDataLayout(),
#endif
                          "helix.range");
    SmallVector<BasicBlock *, 4> Exiting;
    L.getExitingBlocks(Exiting);
    for (BasicBlock *BB : Exiting) {
      auto *Br = dyn_cast<BranchInst>(BB->getTerminator());
      if (BB == Latch || !Br || !Br->isConditional()) continue;
      const bool ExitOnTrue = !L.contains(Br->getSuccessor(0));
      if (!L.contains(Br->getSuccessor(ExitOnTrue ? 1 : 0)) ||
          !onlyThrows(Br->getSuccessor(ExitOnTrue ? 0 : 1))) {
        continue;
      }
      // The compiler may have moved the comparison out of the loop already.
      if (L.isLoopInvariant(Br->getCondition())) {
        if (isa<Constant>(Br->getCondition())) continue;
        Flags.push_back({Br->getCondition(), ExitOnTrue});
        Removed.push_back(Br);
        continue;
      }
      SmallVector<Test, 2> Needed;
      if (!testsFor(L, *Br, ExitOnTrue, Iterations, Needed)) continue;
      bool Possible = true;
      for (const Test &T : Needed) {
        if (SE.isLoopEntryGuardedByCond(
                &L, ICmpInst::getInversePredicate(T.Pred), T.LHS, T.RHS)) {
          return false; // the loop always throws, or is left another way
        }
        Possible &= Expander.isSafeToExpandAt(T.LHS, At) &&
                    Expander.isSafeToExpandAt(T.RHS, At);
      }
      if (!Possible) continue;
      for (const Test &T : Needed) {
        if (!SE.isLoopEntryGuardedByCond(&L, T.Pred, T.LHS, T.RHS)) {
          Tests.push_back(T);
        }
      }
      Removed.push_back(Br);
    }
    if (Removed.empty()) return false;
    if (!Tests.empty() || !Flags.empty()) {
      SmallVector<const SCEV *, 8> Exprs{Iterations};
      for (const Test &T : Tests) {
        Exprs.push_back(T.LHS);
        Exprs.push_back(T.RHS);
      }
      if (Expander.isHighCostExpansion(Exprs, &L, kExpansionBudget, &TTI, At)) {
        return false;
      }
      addCheckedCopy(L, Checked, Expander, Iterations, Tests, Flags);
    }
    forget(L);
    SmallVector<DominatorTree::UpdateType, 4> Gone;
    for (BranchInst *Br : Removed) {
      BasicBlock *From = Br->getParent();
      Gone.push_back({DominatorTree::Delete, From, dropExit(L, Br)});
    }
    DT.applyUpdates(Gone);
    ChecksRemoved += Removed.size();
    return true;
  }

  // Forgets what was found out about `L` and about the values that it leaves
  // behind. A phi after it stood for a value of this loop alone, and joins two
  // once there is a copy. What was computed from it may name the value itself.
  void forget(const llvm::Loop &L) {
    using namespace llvm;
    SmallVector<BasicBlock *, 4> Exits;
    L.getUniqueExitBlocks(Exits);
    SmallSetVector<Value *, 8> Values;
    for (BasicBlock *Exit : Exits) {
      for (PHINode &PN : Exit->phis()) {
        if (!SE.isSCEVable(PN.getType())) continue;
        Values.insert(&PN);
        for (unsigned I = 0, E = PN.getNumIncomingValues(); I != E; ++I) {
          if (!L.contains(PN.getIncomingBlock(I))) continue;
          SCEVExprContains(SE.getSCEV(PN.getIncomingValue(I)),
                           [&](const SCEV *Op) {
                             if (const auto *U = dyn_cast<SCEVUnknown>(Op)) {
                               auto *Def = dyn_cast<Instruction>(U->getValue());
                               if (Def && L.contains(Def)) Values.insert(Def);
                             }
                             return false;
                           });
        }
      }
    }
    SE.forgetLoop(&L);
    for (Value *V : Values) SE.forgetValue(V);
  }

  // Moves loads of values that never change, such as lengths, ahead of the
  // loop, if the first iteration makes them for sure. Returns whether it did.
  bool hoistInvariantLoads(llvm::Loop &L) {
    using namespace llvm;
    Instruction *At = L.getLoopPreheader()->getTerminator();
    bool Changed = false;
    BasicBlock *BB = L.getHeader();
    bool Reached = true;
    do {
      for (Instruction &I : make_early_inc_range(*BB)) {
        Reached = isGuaranteedToTransferExecutionToSuccessor(&I);
        if (!Reached) break;
        auto *Load = dyn_cast<LoadInst>(&I);
        if (!Load || !Load->isSimple() ||
            !Load->hasMetadata(LLVMContext::MD_invariant_load)) {
          continue;
        }
        bool Moved = false;
        const bool Invariant =
            L.makeLoopInvariant(Load->getPointerOperand(), Moved, At,
                                /*MSSAU=*/nullptr, &SE);
        Changed |= Moved;
        if (!Invariant) continue;
        Load->moveBefore(before(At));
        SE.forgetValue(Load);
        Changed = true;
      }
      BB = BB->getSingleSuccessor();
    } while (Reached && BB && BB != L.getHeader() && L.contains(BB));
    if (Changed) SE.forgetLoop(&L);
    return Changed;
  }

  // What has to hold so that the check at `Br` holds in each iteration, from
  // the first to iteration `Iterations`. Both are counted from 0.
  bool testsFor(const llvm::Loop &L, const llvm::BranchInst &Br,
                bool ExitOnTrue, const llvm::SCEV *Iterations,
                llvm::SmallVectorImpl<Test> &Out) {
    using namespace llvm;
    // The iteration in which the check fails first. It is not computable for
    // a check that some iterations leave out.
    const SCEV *Fail = SE.getExitCount(&L, Br.getParent());
    if (!isa<SCEVCouldNotCompute>(Fail)) {
      if (!isUsable(Fail)) return false;
      Type *Ty = SE.getWiderType(Fail->getType(), Iterations->getType());
      Out.push_back({ICmpInst::ICMP_UGT, SE.getNoopOrZeroExtend(Fail, Ty),
                     SE.getNoopOrZeroExtend(Iterations, Ty)});
      return true;
    }

    // An index that goes down is not computable either: below 0 it is larger
    // than any length. It stays in bounds if it starts there and has at least
    // `Iterations` steps to go before 0.
    if (!DT.dominates(Br.getParent(), L.getLoopLatch())) return false;
    auto *Cmp = dyn_cast<ICmpInst>(Br.getCondition());
    if (!Cmp || !Cmp->getOperand(0)->getType()->isIntegerTy()) return false;
    CmpInst::Predicate Stay =
        ExitOnTrue ? Cmp->getInversePredicate() : Cmp->getPredicate();
    const SCEV *Index = SE.getSCEV(Cmp->getOperand(0));
    const SCEV *Length = SE.getSCEV(Cmp->getOperand(1));
    if (SE.isLoopInvariant(Index, &L)) {
      std::swap(Index, Length);
      Stay = CmpInst::getSwappedPredicate(Stay);
    }
    const auto *IV = dyn_cast<SCEVAddRecExpr>(Index);
    if (Stay != ICmpInst::ICMP_ULT || !IV || IV->getLoop() != &L ||
        !IV->isAffine() || !SE.isLoopInvariant(Length, &L)) {
      return false;
    }
    const auto *Step = dyn_cast<SCEVConstant>(IV->getStepRecurrence(SE));
    if (!Step || !Step->getAPInt().isNegative()) return false;
    const SCEV *Start = IV->getStart();
    if (!isUsable(Start) || !isUsable(Length)) return false;
    const SCEV *Steps =
        SE.getUDivExpr(Start, SE.getConstant(-Step->getAPInt()));
    Type *Ty = SE.getWiderType(Steps->getType(), Iterations->getType());
    Out.push_back({ICmpInst::ICMP_ULT, Start, Length});
    Out.push_back({ICmpInst::ICMP_ULE, SE.getNoopOrZeroExtend(Iterations, Ty),
                   SE.getNoopOrZeroExtend(Steps, Ty)});
    return true;
  }

  static bool isSmall(const llvm::Loop &L) {
    unsigned Size = 0;
    for (const llvm::BasicBlock *BB : L.blocks()) {
      for (const llvm::Instruction &I : *BB) {
        if (I.isDebugOrPseudoInst()) continue;
        if (++Size > kMaxLoopSize) return false;
        if (I.getType()->isTokenTy()) return false;
        if (const auto *CB = llvm::dyn_cast<llvm::CallBase>(&I)) {
          if (CB->cannotDuplicate() || CB->isConvergent()) return false;
        }
      }
      if (!llvm::isa<llvm::BranchInst>(BB->getTerminator())) return false;
    }
    return true;
  }

  // Whether `S` may be computed ahead of the loop. An address of an object
  // would have to be kept as a number. The loop may be left before it uses the
  // divisor of a division, so that one may be poison.
  static bool isUsable(const llvm::SCEV *S) {
    using namespace llvm;
    return !SCEVExprContains(S, [](const SCEV *Op) {
      if (Op->getType()->isPointerTy()) return true;
      const auto *Div = dyn_cast<SCEVUDivExpr>(Op);
      return Div && !isa<SCEVConstant>(Div->getRHS());
    });
  }

  static bool onlyThrows(const llvm::BasicBlock *BB) {
    using namespace llvm;
    for (unsigned Steps = 0; BB && Steps < 4; ++Steps) {
      const Instruction *T = BB->getTerminator();
      if (isa<UnreachableInst>(T)) return true;
      if (const auto *II = dyn_cast<InvokeInst>(T)) {
        BB = II->getNormalDest();
      } else {
        BB = BB->getSingleSuccessor();
      }
    }
    return false;
  }

  // Lets the last block count up to the number of iterations where it asked
  // more than one question, as at the end of a chunk between two polls. What
  // it computed is only needed after the loop then, if at all.
  void countToLast(llvm::Loop &L, llvm::Value *Last) {
    using namespace llvm;
    auto *Br = cast<BranchInst>(L.getLoopLatch()->getTerminator());
    if (isa<CmpInst>(Br->getCondition())) return;
    for (PHINode &PN : L.getHeader()->phis()) {
      if (PN.getType() != Last->getType()) continue;
      const auto *IV = dyn_cast<SCEVAddRecExpr>(SE.getSCEV(&PN));
      if (!IV || IV->getLoop() != &L || !IV->getStart()->isZero() ||
          !IV->isAffine() || !IV->getStepRecurrence(SE)->isOne()) {
        continue;
      }
      auto *Inc =
          dyn_cast<BinaryOperator>(PN.getIncomingValueForBlock(L.getLoopLatch()));
      if (!Inc || Inc->getOpcode() != Instruction::Add ||
          Inc->getOperand(0) != &PN) {
        continue;
      }
      // Nothing may have depended on the counter so far.
      Inc->dropPoisonGeneratingFlags();
      IRBuilder<> B(Br);
      const bool ExitOnTrue = !L.contains(Br->getSuccessor(0));
      Br->setCondition(B.CreateICmp(
          ExitOnTrue ? ICmpInst::ICMP_EQ : ICmpInst::ICMP_NE, &PN, Last));
      return;
    }
  }

  void addCheckedCopy(llvm::Loop &L, llvm::Loop *&Copy,
                      llvm::SCEVExpander &Expander,
                      const llvm::SCEV *Iterations,
                      llvm::ArrayRef<Test> Tests,
                      llvm::ArrayRef<std::pair<llvm::Value *, bool>> Flags) {
    using namespace llvm;
    BasicBlock *Entry = L.getLoopPreheader();
    LLVMContext &Ctx = Entry->getContext();
    Instruction *At = Entry->getTerminator();
    Value *NoneFails = nullptr;
    // One value for the tests and for the end of the loop. The original loop
    // may be left before it looks at what is computed and compared here.
    Value *Last = nullptr;
    auto Expand = [&](const SCEV *S) -> Value * {
      if (SE.getTypeSizeInBits(S->getType()) <
              SE.getTypeSizeInBits(Iterations->getType()) ||
          S != SE.getNoopOrZeroExtend(Iterations, S->getType())) {
        return Expander.expandCodeFor(S, S->getType(), At);
      }
      return IRBuilder<>(At).CreateZExt(Last, S->getType());
    };
    if (!Tests.empty()) {
      Last = Expander.expandCodeFor(Iterations, Iterations->getType(), At);
      Last = IRBuilder<>(At).CreateFreeze(Last);
    }
    // The loop makes a check only after those before it hold, and what it
    // compares may be poison if they do not. Here all are made: each has to be
    // some value by itself, or one that fails could be left out.
    for (const Test &T : Tests) {
      Value *LHS = Expand(T.LHS);
      Value *RHS = Expand(T.RHS);
      IRBuilder<> B(At);
      Value *Holds = B.CreateFreeze(
          B.CreateICmp(T.Pred, LHS, RHS, "helix.range.ok"));
      NoneFails = NoneFails ? B.CreateAnd(NoneFails, Holds) : Holds;
    }
    for (const auto &[Flag, TrueExits] : Flags) {
      IRBuilder<> B(At);
      Value *Holds = B.CreateFreeze(Flag);
      if (TrueExits) Holds = B.CreateNot(Holds);
      NoneFails = NoneFails ? B.CreateAnd(NoneFails, Holds) : Holds;
    }

    BasicBlock *Preheader =
        SplitBlock(Entry, Entry->getTerminator(), &DT, &LI, nullptr,
                   Entry->getName() + ".unchecked");
    SmallVector<DominatorTree::UpdateType, 8> New;
    if (Copy) {
      New.push_back({DominatorTree::Insert, Entry, Copy->getLoopPreheader()});
    } else {
      Copy = cloneAsItIs(L, Entry, Preheader); // `Entry` leads to it already
      ++LoopsCopied;
      SmallVector<Loop::Edge, 4> Exits;
      Copy->getExitEdges(Exits);
      for (const auto &[From, To] : Exits) {
        New.push_back({DominatorTree::Insert, From, To});
      }
    }
    Instruction *Old = Entry->getTerminator();
    IRBuilder<> B(Old);
    B.CreateCondBr(NoneFails, Preheader, Copy->getLoopPreheader(),
                   MDBuilder(Ctx).createBranchWeights(2000, 1));
    Old->eraseFromParent();
    DT.applyUpdates(New);

    if (Last) countToLast(L, Last);
  }

  llvm::Loop *cloneAsItIs(llvm::Loop &L, llvm::BasicBlock *Entry,
                          llvm::BasicBlock *Preheader) {
    using namespace llvm;
    SmallVector<BasicBlock *, 4> Exits;
    L.getUniqueExitBlocks(Exits);
    ValueToValueMapTy VMap;
    SmallVector<BasicBlock *, 8> Blocks;
    Loop *Copy = cloneLoopWithPreheader(Preheader, Entry, &L, VMap, ".checked",
                                        &LI, &DT, Blocks);
    remapInstructionsInBlocks(Blocks, VMap);
    for (BasicBlock *Exit : Exits) {
      for (PHINode &PN : Exit->phis()) {
        for (unsigned I = 0, E = PN.getNumIncomingValues(); I != E; ++I) {
          BasicBlock *From = PN.getIncomingBlock(I);
          if (!L.contains(From)) continue;
          Value *V = PN.getIncomingValue(I);
          auto It = VMap.find(V);
          PN.addIncoming(It == VMap.end() ? V : &*It->second,
                         cast<BasicBlock>(&*VMap[From]));
        }
      }
    }
    keepAsItIs(*Copy);
    return Copy;
  }

  static void keepAsItIs(llvm::Loop &L) {
    using namespace llvm;
    LLVMContext &Ctx = L.getHeader()->getContext();
    SmallVector<Metadata *, 6> Ops{nullptr};
    auto Off = ConstantAsMetadata::get(ConstantInt::getFalse(Ctx));
    Ops.push_back(MDNode::get(
        Ctx, {MDString::get(Ctx, "llvm.loop.vectorize.enable"), Off}));
    Ops.push_back(
        MDNode::get(Ctx, MDString::get(Ctx, "llvm.loop.unroll.disable")));
    Ops.push_back(MDNode::get(
        Ctx, MDString::get(Ctx, "llvm.loop.licm_versioning.disable")));
    Ops.push_back(MDNode::get(Ctx, MDString::get(Ctx, kDone)));
    MDNode *Id = MDNode::getDistinct(Ctx, Ops);
    Id->replaceOperandWith(0, Id);
    L.setLoopID(Id);
  }

  // Returns the block that the branch does not lead to anymore.
  static llvm::BasicBlock *dropExit(const llvm::Loop &L, llvm::BranchInst *Br) {
    using namespace llvm;
    BasicBlock *BB = Br->getParent();
    const bool ExitOnTrue = !L.contains(Br->getSuccessor(0));
    BasicBlock *Exit = Br->getSuccessor(ExitOnTrue ? 0 : 1);
    BasicBlock *Next = Br->getSuccessor(ExitOnTrue ? 1 : 0);
    Exit->removePredecessor(BB, /*KeepOneInputPHIs=*/true);
    BranchInst *Plain = IRBuilder<>(Br).CreateBr(Next);
    Plain->setDebugLoc(Br->getDebugLoc());
    Value *Cond = Br->getCondition();
    Br->eraseFromParent();
    if (auto *I = dyn_cast<Instruction>(Cond)) {
      if (I->use_empty()) I->eraseFromParent();
    }
    return Exit;
  }
};

} // namespace helix

#endif // SCALANATIVE_HELIX_RANGE_CHECKS_H

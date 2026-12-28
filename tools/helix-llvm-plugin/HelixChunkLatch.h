// SPDX-License-Identifier: Apache-2.0
//
// Copyright 2026 Scala Native Contributors
//
// Gives a loop that polls once per chunk one test per iteration.
//
// A strip-mined loop ends each iteration on two tests, whether it is done and
// whether its chunk is full, and counts the iterations of the chunk for the
// second one:
//
//     more = next < n  &  ++count < stride
//
// The chunk ends after a number of iterations that is known when it starts, so
// both tests are one compare with the value the loop's own variable has then:
//
//     end  = n - i > stride ? i + stride : n          in front of the chunk
//     more = next < end
//
// The counter goes away with its test, and with it a register. What ended the
// chunk is found out behind the loop, by the first of the two tests.
//
// This runs after the other loop passes. They know the two tests as they are,
// and learn from them how far the loop goes, and that it is a short way.
//
// `HELIX_SP_CHUNK_LATCH=0` skips the step.

#ifndef SCALANATIVE_HELIX_CHUNK_LATCH_H
#define SCALANATIVE_HELIX_CHUNK_LATCH_H

#include "HelixLlvmCompat.h"

#include "llvm/ADT/STLExtras.h"
#include "llvm/ADT/SmallPtrSet.h"
#include "llvm/ADT/SmallVector.h"
#include "llvm/IR/CFG.h"
#include "llvm/IR/Dominators.h"
#include "llvm/IR/IRBuilder.h"
#include "llvm/IR/Instructions.h"
#include "llvm/IR/PatternMatch.h"
#include "llvm/Transforms/Utils/Local.h"

#include <optional>

namespace helix {

class ChunkLatches {
public:
  explicit ChunkLatches(llvm::Function &F) : F(F) {}

  // Returns the number of loops that changed.
  unsigned run() {
    using namespace llvm;
    SmallVector<BranchInst *, 4> Work;
    for (BasicBlock &BB : F) {
      auto *Br = dyn_cast<BranchInst>(BB.getTerminator());
      if (Br && match(Br)) Work.push_back(Br);
    }
    if (Work.empty()) return 0;
    // Looked at before the first loop changes. No rewrite moves a bound or
    // the inside of another loop, so what holds now holds for all of them.
    DominatorTree DT(F);
    erase_if(Work, [&](BranchInst *Br) {
      const Latch M = *match(Br);
      const auto *BoundI = dyn_cast<Instruction>(M.Bound);
      return !DT.isReachableFromEntry(M.Header) ||
             !DT.dominates(M.Header, Br->getParent()) ||
             // The loop may then use the values of the shared block itself.
             (M.Shared && DT.dominates(M.Shared, M.Header)) ||
             (BoundI && !DT.properlyDominates(BoundI->getParent(), M.Header));
    });
    unsigned N = 0;
    for (BranchInst *Br : Work) N += rewrite(Br);
    return N;
  }

private:
  // The end of an iteration of a strip-mined loop.
  struct Latch {
    llvm::BasicBlock *Header = nullptr;
    // An empty block on the way back that the poll goes through as well, or
    // null when the latch leads straight to the header.
    llvm::BasicBlock *Shared = nullptr;
    llvm::BasicBlock *Exit = nullptr;
    llvm::Instruction *Both = nullptr;
    llvm::ICmpInst *Own = nullptr;
    llvm::PHINode *Count = nullptr;
    // Iterations per chunk.
    uint64_t Stride = 0;
    // The loop goes on while `Tested Pred Bound`, and `Tested` is `Var` or
    // `Var` plus `Step`.
    llvm::CmpInst::Predicate Pred = llvm::CmpInst::BAD_ICMP_PREDICATE;
    llvm::Value *Tested = nullptr;
    llvm::Value *Bound = nullptr;
    llvm::PHINode *Var = nullptr;
    llvm::APInt Step;
  };

  llvm::Function &F;

  // The value that `PN` of the header takes on when the latch goes back.
  static llvm::Value *fromLatch(const llvm::PHINode *PN, const Latch &M,
                                llvm::BasicBlock *From) {
    using namespace llvm;
    Value *V = PN->getIncomingValueForBlock(M.Shared ? M.Shared : From);
    auto *Merged = dyn_cast<PHINode>(V);
    if (M.Shared && Merged && Merged->getParent() == M.Shared) {
      return Merged->getIncomingValueForBlock(From);
    }
    return V;
  }

  // The step of a variable of the header, if it is the same every time.
  static const llvm::ConstantInt *stepOf(llvm::PHINode *PN, const Latch &M,
                                         llvm::BasicBlock *From) {
    using namespace llvm;
    using namespace llvm::PatternMatch;
    if (PN->getParent() != M.Header) return nullptr;
    ConstantInt *Step = nullptr;
    if (!PatternMatch::match(fromLatch(PN, M, From),
                             m_Add(m_Specific(PN), m_ConstantInt(Step)))) {
      return nullptr;
    }
    return Step;
  }

  static bool hasRepeatedPredecessor(llvm::BasicBlock *BB) {
    llvm::SmallPtrSet<llvm::BasicBlock *, 4> Seen;
    for (llvm::BasicBlock *P : predecessors(BB)) {
      if (!Seen.insert(P).second) return true;
    }
    return false;
  }

  // A block of nothing but phis that joins ways to one other block. What a
  // debugger wants to know there does not count.
  static bool isJoin(llvm::BasicBlock *BB) {
    const auto *Br = llvm::dyn_cast<llvm::BranchInst>(BB->getTerminator());
    return Br && Br->isUnconditional() && Br->getSuccessor(0) != BB &&
           llvm::all_of(*BB, [&](const llvm::Instruction &I) {
             return &I == Br || llvm::isa<llvm::PHINode>(I) ||
                    I.isDebugOrPseudoInst();
           });
  }

  // Reads `Test` as the one that ends a chunk.
  static bool matchCount(Latch &M, llvm::Value *Test, llvm::BasicBlock *From,
                         bool TrueGoesOn) {
    using namespace llvm;
    auto *Cmp = dyn_cast<ICmpInst>(Test);
    if (!Cmp) return false;
    const auto *K = dyn_cast<ConstantInt>(Cmp->getOperand(1));
    if (!K || K->getBitWidth() != 32) return false;
    auto *Count = dyn_cast<PHINode>(Cmp->getOperand(0));
    bool Next = false;
    if (!Count) {
      auto *Add = dyn_cast<BinaryOperator>(Cmp->getOperand(0));
      if (!Add || Add->getOpcode() != Instruction::Add) return false;
      Count = dyn_cast<PHINode>(Add->getOperand(0));
      Next = true;
    }
    if (!Count) return false;
    const ConstantInt *Step = stepOf(Count, M, From);
    if (!Step || !Step->isOne()) return false;
    if (Next && fromLatch(Count, M, From) != Cmp->getOperand(0)) return false;

    // The loop goes on while the operand is below `Limit`, from 0 or 1 on.
    uint64_t Limit = K->getZExtValue();
    switch (TrueGoesOn ? Cmp->getPredicate() : Cmp->getInversePredicate()) {
    case CmpInst::ICMP_ULT:
    case CmpInst::ICMP_NE:
      break;
    case CmpInst::ICMP_ULE:
      ++Limit;
      break;
    default:
      return false;
    }
    M.Stride = Next ? Limit : Limit + 1;
    M.Count = Count;
    // One iteration needs no test, and a longer chunk is not one of ours.
    return M.Stride >= 2 && M.Stride <= (1u << 20);
  }

  // Reads `Test` as the one that ends the loop.
  static bool matchOwn(Latch &M, llvm::Value *Test, llvm::BasicBlock *From,
                       bool TrueGoesOn) {
    using namespace llvm;
    auto *Cmp = dyn_cast<ICmpInst>(Test);
    if (!Cmp || !Cmp->getOperand(0)->getType()->isIntegerTy()) return false;
    for (unsigned Side = 0; Side != 2; ++Side) {
      Value *Tested = Cmp->getOperand(Side);
      auto *Var = dyn_cast<PHINode>(Tested);
      if (!Var) {
        auto *Add = dyn_cast<BinaryOperator>(Tested);
        if (!Add || Add->getOpcode() != Instruction::Add) continue;
        Var = dyn_cast<PHINode>(Add->getOperand(0));
        if (!Var || Var->getParent() != M.Header ||
            fromLatch(Var, M, From) != Tested) {
          continue;
        }
      }
      const ConstantInt *Step = stepOf(Var, M, From);
      if (!Step || Step->getBitWidth() < 32 || Step->getBitWidth() > 64) {
        continue;
      }
      CmpInst::Predicate Pred =
          TrueGoesOn ? Cmp->getPredicate() : Cmp->getInversePredicate();
      if (Side == 1) Pred = CmpInst::getSwappedPredicate(Pred);
      const bool ByOne = Step->isOne() || Step->isMinusOne();
      const auto *Next =
          cast<BinaryOperator>(Var == Tested ? fromLatch(Var, M, From) : Tested);
      // Whether it stops at the bound or behind it, for sure. A step of one
      // cannot miss `!=` or the last value in front of the bound. Any other
      // could, unless it is known not to start again from the other end.
      bool Up = !Step->isNegative(), Stops = ByOne;
      switch (Pred) {
      case CmpInst::ICMP_NE:
      // Down in unsigned numbers is an addition that always wraps.
      case CmpInst::ICMP_UGT:
        break;
      case CmpInst::ICMP_SLT:
      case CmpInst::ICMP_SGT:
        Stops |= Next->hasNoSignedWrap();
        break;
      case CmpInst::ICMP_ULT:
        Stops |= Next->hasNoUnsignedWrap();
        break;
      case CmpInst::ICMP_SLE:
      case CmpInst::ICMP_SGE:
        Stops = Next->hasNoSignedWrap();
        break;
      case CmpInst::ICMP_ULE:
        Stops = Next->hasNoUnsignedWrap();
        break;
      default:
        return false;
      }
      if (!Stops || Step->isZero()) return false;
      if (Pred != CmpInst::ICMP_NE &&
          Up != (Pred == CmpInst::ICMP_SLT || Pred == CmpInst::ICMP_ULT ||
                 Pred == CmpInst::ICMP_SLE || Pred == CmpInst::ICMP_ULE)) {
        return false;
      }
      // Chunks that count far into the width of the variable do not occur.
      const uint64_t Size = Step->getValue().abs().getLimitedValue();
      if (Size > (1u << 10)) return false;
      M.Own = Cmp;
      M.Pred = Pred;
      M.Tested = Tested;
      M.Bound = Cmp->getOperand(1 - Side);
      M.Var = Var;
      M.Step = Step->getValue();
      return true;
    }
    return false;
  }

  static std::optional<Latch> match(llvm::BranchInst *Br) {
    using namespace llvm;
    using namespace llvm::PatternMatch;
    if (!Br->isConditional()) return std::nullopt;
    BasicBlock *From = Br->getParent();
    auto *Both = dyn_cast<Instruction>(Br->getCondition());
    if (!Both || !Both->hasOneUse()) return std::nullopt;
    Value *A, *B;
    bool TrueGoesOn;
    if (PatternMatch::match(Both, m_LogicalAnd(m_Value(A), m_Value(B)))) {
      TrueGoesOn = true;
    } else if (PatternMatch::match(Both, m_LogicalOr(m_Value(A), m_Value(B)))) {
      TrueGoesOn = false;
    } else {
      return std::nullopt;
    }
    Latch M;
    M.Both = Both;
    BasicBlock *Back = Br->getSuccessor(TrueGoesOn ? 0 : 1);
    M.Exit = Br->getSuccessor(TrueGoesOn ? 1 : 0);
    if (Back == M.Exit) return std::nullopt;
    if (Back != From && isJoin(Back)) {
      M.Shared = Back;
      Back = cast<BranchInst>(Back->getTerminator())->getSuccessor(0);
    }
    M.Header = Back;
    if (A == B || Back->isEHPad() || M.Exit->isEHPad() || M.Exit == Back ||
        Back->phis().empty()) {
      return std::nullopt;
    }
    // `count ? own : false` ignores the test of the loop where a chunk ends,
    // and with it a variable that wraps there against its flags.
    const auto IsAlwaysAsked = [&](Value *Own) {
      return !isa<SelectInst>(Both) || Both->getOperand(0) == Own;
    };
    // The tests come first. Few latches have them, and a header can have many
    // predecessors.
    if (!(matchCount(M, B, From, TrueGoesOn) &&
          IsAlwaysAsked(A) && matchOwn(M, A, From, TrueGoesOn)) &&
        !(matchCount(M, A, From, TrueGoesOn) &&
          IsAlwaysAsked(B) && matchOwn(M, B, From, TrueGoesOn))) {
      return std::nullopt;
    }
    if (hasRepeatedPredecessor(Back)) return std::nullopt;
    if (M.Shared) {
      if (hasRepeatedPredecessor(M.Shared)) return std::nullopt;
      // The ways in are led around the shared block, to a block of their own.
      // That takes one, and none that comes both ways.
      SmallPtrSet<BasicBlock *, 4> Joined;
      for (BasicBlock *P : predecessors(M.Shared)) {
        if (!isa<BranchInst>(P->getTerminator())) return std::nullopt;
        Joined.insert(P);
      }
      if (pred_size(Back) < 2) return std::nullopt;
      for (BasicBlock *P : predecessors(Back)) {
        if (!isa<BranchInst>(P->getTerminator()) || Joined.contains(P)) {
          return std::nullopt;
        }
      }
    } else {
      // One way in, one way back.
      if (pred_size(Back) != 2) return std::nullopt;
    }
    // The chunks start to count at zero.
    if (!startsAtZero(M, From)) return std::nullopt;
    return M;
  }

  static bool isZero(const llvm::Value *V) {
    const auto *C = llvm::dyn_cast<llvm::ConstantInt>(V);
    return C && C->isZero();
  }

  static bool startsAtZero(const Latch &M, llvm::BasicBlock *From) {
    using namespace llvm;
    for (unsigned I = 0, E = M.Count->getNumIncomingValues(); I != E; ++I) {
      BasicBlock *P = M.Count->getIncomingBlock(I);
      if (P == From) continue;
      Value *V = M.Count->getIncomingValue(I);
      if (P != M.Shared) {
        if (!isZero(V)) return false;
        continue;
      }
      auto *Merged = dyn_cast<PHINode>(V);
      if (!Merged || Merged->getParent() != M.Shared) return false;
      for (unsigned J = 0, N = Merged->getNumIncomingValues(); J != N; ++J) {
        if (Merged->getIncomingBlock(J) != From &&
            !isZero(Merged->getIncomingValue(J))) {
          return false;
        }
      }
    }
    return true;
  }

  // Gives all ways in, the poll's included, a block of their own in front of
  // the header, and the latch its own way back. `Shared` joined the two when
  // there was nothing to do at the start of a chunk.
  static llvm::BasicBlock *unshare(const Latch &M, llvm::BasicBlock *From) {
    using namespace llvm;
    BasicBlock *H = M.Header, *Shared = M.Shared;
    SmallVector<BasicBlock *, 4> Entries, Polls;
    for (BasicBlock *P : predecessors(H)) {
      if (P != Shared) Entries.push_back(P);
    }
    for (BasicBlock *P : predecessors(Shared)) {
      if (P != From) Polls.push_back(P);
    }
    BasicBlock *Chunk = BasicBlock::Create(H->getContext(), "helix.poll.chunk",
                                           H->getParent(), H);
    BranchInst *ChunkBr = BranchInst::Create(H, Chunk);
    ChunkBr->setDebugLoc(Shared->getTerminator()->getDebugLoc());
    for (PHINode &PN : make_early_inc_range(H->phis())) {
      IRBuilder<> B(ChunkBr);
      PHINode *Start = B.CreatePHI(PN.getType(), Entries.size() + Polls.size(),
                                   PN.getName() + ".chunk");
      for (BasicBlock *P : Entries) {
        Start->addIncoming(PN.getIncomingValueForBlock(P), P);
      }
      Value *Back = PN.getIncomingValueForBlock(Shared);
      auto *Merged = dyn_cast<PHINode>(Back);
      if (Merged && Merged->getParent() != Shared) Merged = nullptr;
      for (BasicBlock *P : Polls) {
        Start->addIncoming(Merged ? Merged->getIncomingValueForBlock(P) : Back,
                           P);
      }
      Value *Next = Merged ? Merged->getIncomingValueForBlock(From) : Back;
      for (BasicBlock *P : Entries) {
        PN.removeIncomingValue(P, /*DeletePHIIfEmpty=*/false);
      }
      PN.removeIncomingValue(Shared, /*DeletePHIIfEmpty=*/false);
      Value *Only = Start->hasConstantValue();
      if (Only && Only != &PN && isa<Constant>(Only)) {
        Start->eraseFromParent();
        PN.addIncoming(Only, Chunk);
      } else {
        PN.addIncoming(Start, Chunk);
      }
      PN.addIncoming(Next, From);
    }
    for (BasicBlock *P : Entries) {
      P->getTerminator()->replaceSuccessorWith(H, Chunk);
    }
    for (BasicBlock *P : Polls) {
      P->getTerminator()->replaceSuccessorWith(Shared, Chunk);
    }
    From->getTerminator()->replaceSuccessorWith(Shared, H);
    while (auto *PN = dyn_cast<PHINode>(&Shared->front())) {
      PN->replaceAllUsesWith(PoisonValue::get(PN->getType()));
      PN->eraseFromParent();
    }
    Shared->eraseFromParent();
    return Chunk;
  }

  // The bound of one chunk: where the loop's own variable is after `Stride`
  // iterations, or the bound of the loop if that comes first.
  static llvm::Value *chunkEnd(const Latch &M, llvm::Value *Start,
                               llvm::Instruction *At) {
    using namespace llvm;
    IRBuilder<> B(At);
    B.SetCurrentDebugLocation(M.Own->getDebugLoc());
    auto *Ty = cast<IntegerType>(M.Var->getType());
    const bool Down = M.Step.isNegative();
    // What the test sees first, and the way from there to the last one.
    Value *First = M.Tested == M.Var
                       ? Start
                       : B.CreateAdd(Start, ConstantInt::get(Ty, M.Step));
    // A test that includes the bound still holds one step before.
    const bool Inclusive = CmpInst::isNonStrictPredicate(M.Pred);
    ConstantInt *Way =
        ConstantInt::get(Ty, M.Step.abs().getZExtValue() *
                                 (M.Stride - (Inclusive ? 2 : 1)));
    Value *Left =
        Down ? B.CreateSub(First, M.Bound) : B.CreateSub(M.Bound, First);
    if (M.Pred == CmpInst::ICMP_NE) {
      Left = B.CreateSelect(B.CreateICmpULT(Left, Way), Left, Way);
      return Down ? B.CreateSub(First, Left, "helix.poll.end")
                  : B.CreateAdd(First, Left, "helix.poll.end");
    }
    // The first iteration can be the last one, and past the bound already.
    Value *Full = B.CreateAnd(B.CreateICmp(M.Pred, First, M.Bound),
                              B.CreateICmpUGT(Left, Way));
    return B.CreateSelect(
        Full, Down ? B.CreateSub(First, Way) : B.CreateAdd(First, Way),
        M.Bound, "helix.poll.end");
  }

  // Repeats the loop's own test behind the loop, for those who ask there.
  static void moveOwnTestOut(const Latch &M, llvm::BasicBlock *From) {
    using namespace llvm;
    const auto IsInside = [&](const Use &U) {
      const auto *User = cast<Instruction>(U.getUser());
      const auto *PN = dyn_cast<PHINode>(User);
      return (PN ? PN->getIncomingBlock(U) : User->getParent()) == From &&
             !(PN && PN->getParent() == M.Exit);
    };
    // In the block of the latch nothing but the latch comes after it.
    if (M.Own->getParent() != From || M.Own->use_empty() ||
        any_of(M.Own->uses(), IsInside)) {
      return;
    }
    BasicBlock *Out = M.Exit;
    if (!Out->getSinglePredecessor()) {
      Out = BasicBlock::Create(From->getContext(), "helix.poll.out",
                               From->getParent(), M.Exit);
      BranchInst *Br = BranchInst::Create(M.Exit, Out);
      Br->setDebugLoc(From->getTerminator()->getDebugLoc());
      From->getTerminator()->replaceSuccessorWith(M.Exit, Out);
      M.Exit->replacePhiUsesWith(From, Out);
    }
    Instruction *Again = M.Own->clone();
#if LLVM_VERSION_MAJOR >= 18
    Again->insertBefore(*Out, Out->getFirstInsertionPt());
#else
    Again->insertBefore(&*Out->getFirstInsertionPt());
#endif
    if (Out == M.Exit) {
      for (PHINode &PN : make_early_inc_range(Out->phis())) {
        if (PN.getIncomingValue(0) != M.Own) continue;
        PN.replaceAllUsesWith(Again);
        PN.eraseFromParent();
      }
    }
    // Not the debug values in the loop, which are no uses.
    M.Own->replaceUsesWithIf(Again, [](const Use &) { return true; });
  }

  static bool rewrite(llvm::BranchInst *Br) {
    using namespace llvm;
    const std::optional<Latch> Found = match(Br);
    if (!Found) return false;
    const Latch &M = *Found;
    BasicBlock *From = Br->getParent();
    BasicBlock *Chunk = nullptr;
    if (M.Shared) {
      Chunk = unshare(M, From);
    } else {
      for (BasicBlock *P : predecessors(M.Header)) {
        if (P != From) Chunk = P;
      }
      if (!isa<BranchInst>(Chunk->getTerminator())) return false;
    }
    Value *End = chunkEnd(M, M.Var->getIncomingValueForBlock(Chunk),
                          Chunk->getTerminator());
    IRBuilder<> B(Br);
    B.SetCurrentDebugLocation(M.Own->getDebugLoc());
    const bool TrueGoesOn = Br->getSuccessor(0) == M.Header;
    Br->setCondition(B.CreateICmp(
        TrueGoesOn ? M.Pred : CmpInst::getInversePredicate(M.Pred), M.Tested,
        End));
    auto *CountTest = cast<Instruction>(M.Both->getOperand(0));
    if (CountTest == M.Own) {
      // `and`, `or`, and the two forms of a select, `a ? b : false` and
      // `a ? true : b`.
      for (Value *Op : drop_begin(M.Both->operands())) {
        if (auto *I = dyn_cast<Instruction>(Op)) CountTest = I;
      }
    }
    M.Both->eraseFromParent();
    if (CountTest->use_empty()) CountTest->eraseFromParent();
    RecursivelyDeleteDeadPHINode(M.Count);
    moveOwnTestOut(M, From);
    if (M.Own->use_empty()) M.Own->eraseFromParent();
    return true;
  }
};

} // namespace helix

#endif // SCALANATIVE_HELIX_CHUNK_LATCH_H

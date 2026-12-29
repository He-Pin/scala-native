// SPDX-License-Identifier: Apache-2.0
//
// Copyright 2026 Scala Native Contributors
//
// Reads the address of an object again after a safepoint.
//
// The write barrier marks the card of the slot that was written, and takes its
// number from the bits of the address:
//
//     loop:
//       store ... %obj
//       %bits  = ptrtoint %obj.slot            ; the same in every iteration
//       %index = (%bits - heap base) >> 9
//       store i8 1, cards[%index]
//       poll                                   ; the collector may move %obj
//
// To the optimizer both numbers are the same in every iteration, so it computes
// them once ahead of the loop. References are updated when the object moves,
// numbers are not: the store then goes to the new place of the object and the
// mark to the card of the old one, and the next young collection does not see
// the reference that was stored.
//
// So each use of such a number that a safepoint may precede gets its own copy,
// computed from the reference right there. This holds for what still tells the
// place of the object: the address with something added to it, shifted, or as
// an index into a table. What no longer does is a value of the program like any
// other and is computed once, or two parts of a loop could disagree about it:
// the number of elements ahead of an aligned address, a distance, a hash. The
// outcome of a comparison is kept as well: the compiler only asks whether an
// address is in the heap, and that does not change when the object moves.
//
// The optimizer may also merge such numbers where paths meet:
//
//     %index = phi [ %index.a, %left ], [ %index.b, %right ]
//
// If one is needed past a safepoint, the references are merged instead,
// together with which of the numbers it was, and the number is computed below
// them. PHI nodes that merge each other around a loop are taken together.
//
// Some numbers are left as they are, and counted: one that is advanced around a
// loop, one that is merged on the way into a landing pad, and one that would
// take too many copies because it depends on a long row of merges. Then the
// object has to stay where it is for as long as the number is in use. The place
// of the object is merged just like the number, and is handed to the caller as
// something to pin at each safepoint in between. What is computed again from
// the reference agrees with the number then, too.

#ifndef SCALANATIVE_HELIX_ADDRESS_BITS_H
#define SCALANATIVE_HELIX_ADDRESS_BITS_H

#include "HelixLlvmCompat.h"

#include "llvm/ADT/DenseMap.h"
#include "llvm/ADT/DenseSet.h"
#include "llvm/ADT/DepthFirstIterator.h"
#include "llvm/ADT/PostOrderIterator.h"
#include "llvm/ADT/STLExtras.h"
#include "llvm/ADT/SetVector.h"
#include "llvm/ADT/SmallPtrSet.h"
#include "llvm/ADT/SmallVector.h"
#include "llvm/Analysis/ValueTracking.h"
#include "llvm/IR/CFG.h"
#include "llvm/IR/Constants.h"
#include "llvm/IR/Function.h"
#include "llvm/IR/InstrTypes.h"
#include "llvm/IR/Instructions.h"
#include "llvm/IR/IntrinsicInst.h"
#include "llvm/IR/PatternMatch.h"
#include "llvm/IR/ValueHandle.h"
#include "llvm/Transforms/Utils/BasicBlockUtils.h"

namespace helix {

class AddressBits {
public:
  using SafepointTest = bool (*)(const llvm::CallBase &);
  // Of the values in the address space of references, those that can move.
  using ReferenceTest = bool (*)(const llvm::Value *);

  AddressBits(llvm::Function &F, SafepointTest IsSafepoint,
              ReferenceTest IsReference)
      : F(F), IsSafepoint(IsSafepoint), IsReference(IsReference) {}

  // Uses that got a copy of their own.
  unsigned Recomputed = 0;
  // Merged numbers that are computed from merged references now.
  unsigned Split = 0;
  // Numbers that are used past a safepoint and stay as they are.
  unsigned Merged = 0;
  // An address in the object that has to stay in place at the safepoint, or
  // zero if there is none.
  llvm::SmallVector<std::pair<llvm::CallBase *, llvm::WeakTrackingVH>, 4> Pins;

  void run() {
    collect();
    if (Derived.empty()) return;
    // A PHI node with one entry merges nothing, and it is in the way where the
    // edge of an invoke has to be split.
    bool AnyFolded = false;
    for (llvm::BasicBlock &BB : F) {
      if (!BB.getSinglePredecessor()) continue;
      AnyFolded |= llvm::FoldSingleEntryPHINodes(&BB);
    }
    if (AnyFolded) collectAgain();
    countSafepoints();
    if (!AnySafepoint) return;
    if (splitMerged()) collectAgain();
    // An operand comes before its user.
    for (size_t I = 0, E = Nodes.size(); I != E; ++I) repair(Nodes[I]);
    for (llvm::Instruction *I : llvm::reverse(Nodes)) {
      if (I->use_empty()) I->eraseFromParent();
    }
    if (!AnyLeft) return;
    collectAgain();
    // The place of the object is read where the pointer is.
    for (size_t I = 0, E = RawNodes.size(); I != E; ++I) repair(RawNodes[I]);
    collectAgain();
    keepInPlace();
  }

private:
  using ValueSet = llvm::DenseSet<const llvm::Value *>;
  using PhiSet = llvm::SmallSetVector<llvm::PHINode *, 8>;

  llvm::Function &F;
  SafepointTest IsSafepoint;
  ReferenceTest IsReference;
  bool AnySafepoint = false;
  // Computed from the address of a reference. The collector does not update it.
  ValueSet Derived;
  // Of those, the plain pointers into the object, by casts and offsets alone.
  // The plugin has a step of its own that computes them again.
  ValueSet Raw;
  // The others, in the order of the definitions.
  llvm::SmallVector<llvm::Instruction *, 32> Nodes;
  llvm::SmallVector<llvm::Instruction *, 32> RawNodes;
  // Safepoints ahead of an instruction in its block, and in a block.
  llvm::DenseMap<const llvm::Instruction *, unsigned> Before;
  llvm::DenseMap<const llvm::BasicBlock *, unsigned> InBlock;
  llvm::SmallPtrSet<const llvm::BasicBlock *, 32> Reachable;
  llvm::DenseMap<std::pair<llvm::Instruction *, llvm::Instruction *>,
                 llvm::Instruction *>
      Copies;

  // A number may be left as it is.
  bool AnyLeft = false;
  // The instructions that merged numbers may still add to the function.
  unsigned Budget = 256;

  // An address, and a reference that is compressed, take at least as many.
  static constexpr unsigned MinAddressBits = 32;
  // The instructions that one web of merged numbers may take.
  static constexpr unsigned MaxCopies = 64;

  static bool isReferenceType(const llvm::Type *Ty) {
    return Ty->isPointerTy() && Ty->getPointerAddressSpace() == 1;
  }

  // How many of the low bits of a number have been shifted out.
  static unsigned droppedBits(const llvm::Value *V) {
    using namespace llvm::PatternMatch;
    unsigned Dropped = 0;
    for (;;) {
      const llvm::Value *From;
      const llvm::APInt *Shift;
      if (match(V, m_Shr(m_Value(From), m_APInt(Shift)))) {
        Dropped += Shift->getLimitedValue(64);
      } else if (!match(V, m_ZExtOrSExt(m_Value(From))) &&
                 !match(V, m_Trunc(m_Value(From)))) {
        return Dropped;
      }
      V = From;
    }
  }

  // Whether the instruction computes, from an address or a number that moves
  // with an object, another one that does. What is a reference again is updated
  // by the collector.
  template <typename Fn>
  static bool movesWithObject(const llvm::Instruction &I, Fn Moves) {
    using namespace llvm::PatternMatch;
    if (isReferenceType(I.getType())) return false;
    auto Operand = [&](unsigned N) { return Moves(I.getOperand(N)); };
    const llvm::APInt *Mask;
    switch (I.getOpcode()) {
    case llvm::Instruction::PtrToInt:
    case llvm::Instruction::IntToPtr:
    case llvm::Instruction::AddrSpaceCast:
    case llvm::Instruction::BitCast:
    case llvm::Instruction::ZExt:
    case llvm::Instruction::SExt:
    case llvm::Instruction::Freeze:
    case llvm::Instruction::ExtractElement:
      return Operand(0);
    case llvm::Instruction::InsertElement:
    case llvm::Instruction::ShuffleVector:
      return Operand(0) || Operand(1);
    case llvm::Instruction::Select:
      return Operand(1) || Operand(2);
    case llvm::Instruction::Trunc:
      return Operand(0) &&
             I.getType()->getScalarSizeInBits() >= MinAddressBits;
    case llvm::Instruction::Add:
    case llvm::Instruction::Or:
      return Operand(0) != Operand(1);
    case llvm::Instruction::Sub:
    case llvm::Instruction::Shl:
    case llvm::Instruction::LShr:
    case llvm::Instruction::AShr:
      return Operand(0) && !Operand(1);
    case llvm::Instruction::And:
      // The low bits alone say how the address is aligned.
      return match(&I, m_And(m_Value(), m_APInt(Mask))) && Operand(0) &&
             Mask->getActiveBits() + droppedBits(I.getOperand(0)) >=
                 MinAddressBits;
    case llvm::Instruction::GetElementPtr:
      return llvm::count_if(I.operands(), [&](const llvm::Use &U) {
               return Moves(U.get());
             }) == 1;
    case llvm::Instruction::Call: {
      const auto *Call = llvm::dyn_cast<llvm::IntrinsicInst>(&I);
      return Call && Call->getIntrinsicID() == llvm::Intrinsic::usub_sat &&
             Operand(0) && !Operand(1);
    }
    default:
      return false;
    }
  }

  bool usesAddress(const llvm::Instruction &I) const {
    return movesWithObject(I, [&](const llvm::Value *V) {
      return Derived.contains(V) ||
             (isReferenceType(V->getType()) && IsReference(V));
    });
  }

  bool isRaw(const llvm::Instruction &I) const {
    if (!I.getType()->isPointerTy()) return false;
    if (const auto *Cast = llvm::dyn_cast<llvm::AddrSpaceCastInst>(&I)) {
      return isReferenceType(Cast->getSrcTy());
    }
    if (const auto *Gep = llvm::dyn_cast<llvm::GetElementPtrInst>(&I)) {
      return Raw.contains(Gep->getPointerOperand()) &&
             llvm::none_of(Gep->indices(), [&](const llvm::Use &U) {
               return Derived.contains(U.get());
             });
    }
    return false;
  }

  void collect() {
    // Every block after those that dominate it.
    llvm::ReversePostOrderTraversal<llvm::Function *> Order(&F);
    for (llvm::BasicBlock *BB : Order) {
      for (llvm::Instruction &I : *BB) {
        if (!usesAddress(I)) continue;
        Derived.insert(&I);
        if (isRaw(I)) {
          Raw.insert(&I);
          RawNodes.push_back(&I);
        } else {
          Nodes.push_back(&I);
        }
      }
    }
  }

  // The blocks have new definitions.
  void collectAgain() {
    Nodes.clear();
    RawNodes.clear();
    Copies.clear();
    Derived.clear();
    Raw.clear();
    Before.clear();
    InBlock.clear();
    collect();
    countSafepoints();
  }

  void countSafepoints() {
    Reachable.clear();
    for (llvm::BasicBlock *BB : llvm::depth_first(&F)) Reachable.insert(BB);
    for (llvm::BasicBlock &BB : F) {
      unsigned Count = 0;
      for (llvm::Instruction &I : BB) {
        Before[&I] = Count;
        const auto *Call = llvm::dyn_cast<llvm::CallBase>(&I);
        if (Call && IsSafepoint(*Call)) ++Count;
      }
      InBlock[&BB] = Count;
      if (Count != 0 && Reachable.contains(&BB)) AnySafepoint = true;
    }
  }

  // Whether a path from the definition to the use has a safepoint. One that
  // comes back to the definition computes the value again.
  bool isPastSafepoint(const llvm::Instruction &Def, const llvm::Use &U) const {
    const auto *User = llvm::cast<llvm::Instruction>(U.getUser());
    const llvm::BasicBlock *BB = User->getParent();
    const llvm::BasicBlock *Home = Def.getParent();
    unsigned Count = 0;
    if (const auto *Phi = llvm::dyn_cast<llvm::PHINode>(User)) {
      BB = Phi->getIncomingBlock(U);
      Count = InBlock.lookup(BB);
    } else {
      auto Known = Before.find(User);
      if (Known == Before.end()) return false; // A copy, it is where its use is
      Count = Known->second;
    }
    if (BB == Home) return Count != Before.lookup(&Def);
    if (Count != 0 || InBlock.lookup(Home) != Before.lookup(&Def)) return true;
    llvm::SmallPtrSet<const llvm::BasicBlock *, 16> Seen;
    llvm::SmallVector<const llvm::BasicBlock *, 16> Work;
    Work.push_back(BB);
    while (!Work.empty()) {
      for (const llvm::BasicBlock *Pred :
           llvm::predecessors(Work.pop_back_val())) {
        if (Pred == Home || !Seen.insert(Pred).second) continue;
        if (InBlock.lookup(Pred) != 0) return true;
        Work.push_back(Pred);
      }
    }
    return false;
  }

  // ---- A copy for each use ----

  // What is known of the numbers may not hold for the place the object is at
  // now, such as which of two addresses is the larger one.
  static void forgetFlags(llvm::Instruction &I) {
    if (!llvm::isa<llvm::GetElementPtrInst>(I)) I.dropPoisonGeneratingFlags();
  }

  llvm::Instruction *copyBefore(llvm::Instruction *Node,
                                llvm::Instruction *Point) {
    if (llvm::Instruction *Done = Copies.lookup({Node, Point})) return Done;
    llvm::Instruction *Copy = Node->clone();
    forgetFlags(*Copy);
    for (llvm::Use &Op : Copy->operands()) {
      if (Derived.contains(Op.get())) {
        Op.set(copyBefore(llvm::cast<llvm::Instruction>(Op.get()), Point));
      }
    }
    Copy->insertBefore(before(Point));
    Derived.insert(Copy);
    Copies[{Node, Point}] = Copy;
    return Copy;
  }

  // The number would have to be computed on the way into a landing pad.
  static bool isUnwindEdge(const llvm::PHINode &Phi,
                           const llvm::BasicBlock *From) {
    const auto *Invoke =
        llvm::dyn_cast<llvm::InvokeInst>(From->getTerminator());
    return Invoke && Invoke->getUnwindDest() == Phi.getParent();
  }

  llvm::Instruction *placeFor(llvm::Use &U) {
    auto *User = llvm::cast<llvm::Instruction>(U.getUser());
    auto *Phi = llvm::dyn_cast<llvm::PHINode>(User);
    if (!Phi) return User;
    llvm::BasicBlock *From = Phi->getIncomingBlock(U);
    if (From->getTerminator()->isEHPad()) return nullptr;
    if (!llvm::isa<llvm::InvokeInst>(From->getTerminator())) {
      return From->getTerminator();
    }
    // The value has to be computed past the call that ends the block.
    if (isUnwindEdge(*Phi, From)) return nullptr;
    llvm::BasicBlock *Edge = llvm::SplitEdge(From, Phi->getParent());
    InBlock[Edge] = 0;
    return Edge->getTerminator();
  }

  void repair(llvm::Instruction *Node) {
    llvm::SmallVector<llvm::Use *, 8> Stale;
    for (llvm::Use &U : Node->uses()) {
      if (isPastSafepoint(*Node, U)) Stale.push_back(&U);
    }
    for (llvm::Use *U : Stale) {
      llvm::Instruction *Point = placeFor(*U);
      if (!Point) {
        AnyLeft = true;
        continue;
      }
      U->set(copyBefore(Node, Point));
      ++Recomputed;
    }
  }

  // ---- Merged numbers ----

  bool follows(llvm::Instruction &I,
               const llvm::SetVector<llvm::Instruction *> &Found) const {
    return movesWithObject(I, [&](llvm::Value *V) {
      auto *From = llvm::dyn_cast<llvm::Instruction>(V);
      return Derived.contains(V) || (From && Found.contains(From));
    });
  }

  // What is computed from a number merged by a PHI node, with those nodes, in
  // an order in which one that is not a PHI node comes after an operand.
  llvm::SetVector<llvm::Instruction *> computedFromMerged() const {
    llvm::SetVector<llvm::Instruction *> Found;
    for (llvm::BasicBlock &BB : F) {
      if (!Reachable.contains(&BB)) continue;
      for (llvm::PHINode &Phi : BB.phis()) {
        if (!isReferenceType(Phi.getType()) &&
            llvm::any_of(Phi.incoming_values(), [&](const llvm::Use &U) {
              return Derived.contains(U.get());
            })) {
          Found.insert(&Phi);
        }
      }
    }
    for (size_t Next = 0; Next != Found.size(); ++Next) {
      for (llvm::User *U : Found[Next]->users()) {
        auto *I = llvm::cast<llvm::Instruction>(U);
        if (!Reachable.contains(I->getParent())) continue;
        if (llvm::isa<llvm::PHINode>(I) ? !isReferenceType(I->getType())
                                        : follows(*I, Found)) {
          Found.insert(I);
        }
      }
    }
    // Two operands of one may have been found one after the other.
    while (Found.remove_if([&](llvm::Instruction *I) {
      return !llvm::isa<llvm::PHINode>(I) && !follows(*I, Found);
    })) {
    }
    return Found;
  }

  // Those from which a value is computed that is used past a safepoint.
  llvm::SmallPtrSet<llvm::Instruction *, 16>
  neededPastSafepoint(const llvm::SetVector<llvm::Instruction *> &Found) const {
    llvm::SmallPtrSet<llvm::Instruction *, 16> Needed;
    llvm::SmallVector<llvm::Instruction *, 16> Work;
    for (llvm::Instruction *I : Found) {
      bool Now = llvm::any_of(I->uses(), [&](const llvm::Use &U) {
        return isPastSafepoint(*I, U);
      });
      if (const auto *Phi = llvm::dyn_cast<llvm::PHINode>(I)) {
        for (unsigned E = 0; !Now && E != Phi->getNumIncomingValues(); ++E) {
          auto *In =
              llvm::dyn_cast<llvm::Instruction>(Phi->getIncomingValue(E));
          Now = In && (Derived.contains(In) || Found.contains(In)) &&
                isUnwindEdge(*Phi, Phi->getIncomingBlock(E));
        }
      }
      if (Now && Needed.insert(I).second) Work.push_back(I);
    }
    while (!Work.empty()) {
      for (llvm::Use &Op : Work.pop_back_val()->operands()) {
        auto *From = llvm::dyn_cast<llvm::Instruction>(Op.get());
        if (From && Found.contains(From) && Needed.insert(From).second) {
          Work.push_back(From);
        }
      }
    }
    return Needed;
  }

  // While merged numbers are split. A node stays in its block until the end, so
  // that no new instruction takes its place in the sets.
  llvm::SetVector<llvm::Instruction *> FromMerged;
  llvm::SmallPtrSet<const llvm::PHINode *, 16> Gone;
  llvm::SmallPtrSet<const llvm::PHINode *, 16> Tried;

  bool splitMerged() {
    FromMerged = computedFromMerged();
    if (FromMerged.empty()) return false;
    llvm::SmallPtrSet<llvm::Instruction *, 16> Needed =
        neededPastSafepoint(FromMerged);
    if (Needed.empty()) return false;
    llvm::SmallVector<llvm::PHINode *, 16> Phis;
    llvm::ReversePostOrderTraversal<llvm::Function *> Order(&F);
    for (llvm::BasicBlock *BB : Order) {
      for (llvm::PHINode &Phi : BB->phis()) {
        if (Needed.contains(&Phi)) Phis.push_back(&Phi);
      }
    }
    for (llvm::PHINode *Phi : Phis) {
      if (!trySplit(Phi)) AnyLeft = true;
    }
    for (llvm::PHINode *Phi : Phis) {
      if (Gone.contains(Phi)) Phi->eraseFromParent();
    }
    return !Gone.empty();
  }

  bool isMergedNumber(const llvm::Value *V) const {
    const auto *Phi = llvm::dyn_cast<llvm::PHINode>(V);
    return Phi && !Gone.contains(Phi) &&
           FromMerged.contains(const_cast<llvm::PHINode *>(Phi));
  }

  // Computed again below the merged references.
  bool isStep(const llvm::Value *V) const {
    if (Derived.contains(V)) return true;
    const auto *I = llvm::dyn_cast<llvm::Instruction>(V);
    return I && !llvm::isa<llvm::PHINode>(I) &&
           FromMerged.contains(const_cast<llvm::Instruction *>(I));
  }

  bool trySplit(llvm::PHINode *First) {
    if (Gone.contains(First)) return true;
    if (!Tried.insert(First).second) return false;
    // With the nodes it merges, and those that they merge.
    PhiSet Web;
    llvm::SmallSetVector<llvm::Value *, 8> Values;
    Web.insert(First);
    for (unsigned Next = 0; Next != Web.size(); ++Next) {
      if (Web[Next]->getParent()->getFirstInsertionPt() ==
          Web[Next]->getParent()->end()) {
        return false;
      }
      for (llvm::Value *V : Web[Next]->incoming_values()) {
        if (isMergedNumber(V)) {
          Web.insert(llvm::cast<llvm::PHINode>(V));
        } else {
          Values.insert(V);
        }
      }
    }
    for (llvm::PHINode *Phi : Web) Tried.insert(Phi);
    // Whatever becomes of the rest, it does not take fewer copies.
    if (copiesFor(Web, Values.getArrayRef()) > MaxCopies) return false;
    // Another merged number that a value is computed from goes first. If it is
    // computed from this one, the number is advanced around a loop.
    llvm::SmallPtrSet<const llvm::Value *, 16> Seen;
    llvm::SmallVector<llvm::Value *, 16> Work(Values.begin(), Values.end());
    while (!Work.empty()) {
      llvm::Value *V = Work.pop_back_val();
      if (!Seen.insert(V).second) continue;
      if (isMergedNumber(V)) {
        if (!trySplit(llvm::cast<llvm::PHINode>(V))) return false;
      } else if (isStep(V)) {
        auto *I = llvm::cast<llvm::Instruction>(V);
        Work.append(I->value_op_begin(), I->value_op_end());
      }
    }
    unsigned Size = copiesFor(Web, Values.getArrayRef());
    if (Size > MaxCopies || Size > Budget) return false;
    Budget -= Size;
    split(Web);
    return true;
  }

  // The instructions that it takes to compute the numbers below the merged
  // references: `split` does so for each node, and for each value it may be.
  unsigned copiesFor(const PhiSet &Web,
                     llvm::ArrayRef<llvm::Value *> Values) const {
    unsigned Size = 0;
    for (llvm::Value *First : Values) {
      llvm::SmallPtrSet<const llvm::Value *, 16> Seen;
      llvm::SmallVector<llvm::Value *, 16> Work(1, First);
      while (!Work.empty() && Size <= MaxCopies) {
        llvm::Value *V = Work.pop_back_val();
        if (!llvm::isa<llvm::Instruction>(V) || !Seen.insert(V).second) {
          continue;
        }
        ++Size;
        if (!isStep(V)) continue;
        auto *I = llvm::cast<llvm::Instruction>(V);
        Work.append(I->value_op_begin(), I->value_op_end());
      }
    }
    return std::min<size_t>(Size, MaxCopies + 1) * Web.size();
  }

  // A PHI node for each one of the web: V where the web merges Values[Which],
  // and any value where it merges another.
  struct Below {
    Below(const PhiSet &Web, llvm::ArrayRef<llvm::Value *> Values)
        : Web(Web), Values(Values) {}
    const PhiSet &Web;
    llvm::ArrayRef<llvm::Value *> Values;
    llvm::DenseMap<std::pair<unsigned, llvm::Value *>,
                   llvm::SmallVector<llvm::PHINode *, 4>>
        Merges;
  };

  llvm::SmallVector<llvm::PHINode *, 4> newWeb(const PhiSet &Web,
                                               llvm::Type *Ty) {
    llvm::SmallVector<llvm::PHINode *, 4> New;
    for (llvm::PHINode *Phi : Web) {
      New.push_back(llvm::PHINode::Create(Ty, Phi->getNumIncomingValues(), "",
                                          before(Phi)));
    }
    return New;
  }

  template <typename Fn>
  void fillWeb(const PhiSet &Web, llvm::ArrayRef<llvm::PHINode *> New,
               Fn ValueFor) {
    for (unsigned N = 0; N != Web.size(); ++N) {
      for (unsigned E = 0; E != Web[N]->getNumIncomingValues(); ++E) {
        llvm::Value *In = Web[N]->getIncomingValue(E);
        auto *Same = llvm::find_if(
            Web, [&](const llvm::PHINode *Phi) { return Phi == In; });
        New[N]->addIncoming(Same != Web.end() ? New[Same - Web.begin()]
                                              : ValueFor(In),
                            Web[N]->getIncomingBlock(E));
      }
    }
  }

  void split(const PhiSet &Web) {
    llvm::SmallSetVector<llvm::Value *, 8> Values;
    for (llvm::PHINode *Phi : Web) {
      for (llvm::Value *V : Phi->incoming_values()) {
        auto *In = llvm::dyn_cast<llvm::PHINode>(V);
        if (!In || !Web.contains(In)) Values.insert(V);
      }
    }
    auto *Int32 = llvm::Type::getInt32Ty(F.getContext());
    llvm::SmallVector<llvm::PHINode *, 4> Taken;
    if (Values.size() > 1) {
      Taken = newWeb(Web, Int32);
      fillWeb(Web, Taken, [&](llvm::Value *V) -> llvm::Value * {
        return llvm::ConstantInt::get(Int32,
                                      llvm::find(Values, V) - Values.begin());
      });
    }
    Below To(Web, Values.getArrayRef());
    llvm::SmallVector<llvm::Value *, 4> Results;
    for (unsigned N = 0; N != Web.size(); ++N) {
      llvm::Instruction *Point = &*Web[N]->getParent()->getFirstInsertionPt();
      llvm::Value *Result = nullptr;
      if (llvm::all_of(Web[N]->users(), [&](llvm::User *U) {
            auto *Phi = llvm::dyn_cast<llvm::PHINode>(U);
            return Phi && Web.contains(Phi);
          })) {
        Results.push_back(llvm::PoisonValue::get(Web[N]->getType()));
        continue;
      }
      for (unsigned Which = 0; Which != Values.size(); ++Which) {
        llvm::DenseMap<llvm::Value *, llvm::Value *> Known;
        llvm::Value *Number =
            computeBelow(Values[Which], Which, N, To, Point, Known);
        if (!Result) {
          Result = Number;
          continue;
        }
        auto *This =
            llvm::CmpInst::Create(llvm::Instruction::ICmp,
                                  llvm::CmpInst::ICMP_EQ, Taken[N],
                                  llvm::ConstantInt::get(Int32, Which));
        This->insertBefore(before(Point));
        auto *Select = llvm::SelectInst::Create(This, Number, Result);
        Select->insertBefore(before(Point));
        Derived.insert(Select);
        Result = Select;
      }
      Results.push_back(Result);
    }
    for (unsigned N = 0; N != Web.size(); ++N) {
      Web[N]->replaceAllUsesWith(Results[N]);
      Gone.insert(Web[N]);
      ++Split;
    }
  }

  llvm::Value *
  computeBelow(llvm::Value *V, unsigned Which, unsigned N, Below &To,
               llvm::Instruction *Point,
               llvm::DenseMap<llvm::Value *, llvm::Value *> &Known) {
    if (!llvm::isa<llvm::Instruction>(V)) return V;
    if (llvm::Value *Done = Known.lookup(V)) return Done;
    if (isStep(V)) {
      llvm::Instruction *Copy = llvm::cast<llvm::Instruction>(V)->clone();
      forgetFlags(*Copy);
      for (llvm::Use &Op : Copy->operands()) {
        Op.set(computeBelow(Op.get(), Which, N, To, Point, Known));
      }
      Copy->insertBefore(before(Point));
      Derived.insert(Copy);
      Known[V] = Copy;
      return Copy;
    }
    auto &Merge = To.Merges[{Which, V}];
    if (Merge.empty()) {
      llvm::Type *Ty = V->getType();
      llvm::Value *Any =
          isReferenceType(Ty)
              ? llvm::cast<llvm::Value>(llvm::Constant::getNullValue(Ty))
              : llvm::PoisonValue::get(Ty);
      Merge = newWeb(To.Web, Ty);
      fillWeb(To.Web, Merge, [&](llvm::Value *In) {
        return In == To.Values[Which] ? V : Any;
      });
    }
    Known[V] = Merge[N];
    return Merge[N];
  }

  // ---- Numbers that are left as they are ----

  // The address of a reference that the number is computed from.
  llvm::DenseMap<llvm::Value *, llvm::Value *> Places;

  // `At` computes something from the value.
  llvm::Value *placeOf(llvm::Value *V, llvm::Instruction *At) {
    auto *Int64 = llvm::Type::getInt64Ty(F.getContext());
    llvm::Value *None = llvm::ConstantInt::get(Int64, 0);
    if (isReferenceType(V->getType())) {
      if (!IsReference(V) || llvm::isa<llvm::Constant>(V)) return None;
      auto *Place = new llvm::PtrToIntInst(V, Int64);
      Place->insertBefore(before(At));
      return Place;
    }
    auto *I = llvm::dyn_cast<llvm::Instruction>(V);
    if (!I || (!Derived.contains(I) && !FromMerged.contains(I))) return None;
    if (llvm::Value *Known = Places.lookup(I)) return Known;
    if (auto *Phi = llvm::dyn_cast<llvm::PHINode>(I)) {
      unsigned Count = Phi->getNumIncomingValues();
      auto *Place = llvm::PHINode::Create(Int64, Count);
      Place->insertBefore(before(Phi));
      Places[I] = Place; // It may be one of the values that it merges.
      for (unsigned E = 0; E != Count; ++E) {
        Place->addIncoming(placeOf(Phi->getIncomingValue(E), nullptr),
                           Phi->getIncomingBlock(E));
      }
      return Place;
    }
    // One operand moves with the object, or it is one of two that does.
    llvm::SmallVector<llvm::Value *, 2> Found;
    for (llvm::Value *Op : I->operand_values()) {
      if (Found.size() == 2) break;
      llvm::Value *Place = placeOf(Op, I);
      if (Place != None) Found.push_back(Place);
    }
    llvm::Value *Place = Found.empty() ? None : Found[0];
    auto *Select = llvm::dyn_cast<llvm::SelectInst>(I);
    if (Select && Found.size() == 2 && Found[0] != Found[1]) {
      auto *Which = llvm::SelectInst::Create(Select->getCondition(), Found[0],
                                             Found[1]);
      Which->insertBefore(before(I));
      Place = Which;
    }
    Places[I] = Place;
    return Place;
  }

  // The object that a number is computed from does not move at the safepoints
  // across which the number is live.
  void keepInPlace() {
    FromMerged = computedFromMerged();
    llvm::SmallVector<llvm::Instruction *, 16> Left;
    for (llvm::Instruction *I : Nodes) Left.push_back(I);
    for (llvm::Instruction *I : FromMerged) {
      if (!Derived.contains(I)) Left.push_back(I);
    }
    for (llvm::Instruction *I : Left) {
      llvm::SmallVector<llvm::CallBase *, 8> Across = safepointsAcross(*I);
      if (Across.empty()) continue;
      ++Merged;
      llvm::Value *Place = placeOf(I, nullptr);
      if (llvm::isa<llvm::Constant>(Place)) continue;
      for (llvm::CallBase *Call : Across) {
        // The object of a pointer that a call takes is pinned anyway.
        if (I->getType()->isPointerTy() &&
            llvm::is_contained(Call->args(), I)) {
          continue;
        }
        if (Pinned.insert({Call, Place}).second) {
          Pins.push_back({Call, llvm::WeakTrackingVH(Place)});
        }
      }
    }
  }

  llvm::DenseSet<std::pair<llvm::CallBase *, llvm::Value *>> Pinned;

  // The safepoints on a path from the definition to a use.
  llvm::SmallVector<llvm::CallBase *, 8>
  safepointsAcross(const llvm::Instruction &Def) const {
    llvm::SmallVector<llvm::CallBase *, 8> Across;
    const llvm::BasicBlock *Home = Def.getParent();
    // Of a block, the uses that are not at its end.
    llvm::DenseMap<const llvm::BasicBlock *,
                   llvm::SmallPtrSet<const llvm::Instruction *, 4>>
        Inside;
    llvm::SetVector<const llvm::BasicBlock *> LiveIn;
    llvm::SetVector<const llvm::BasicBlock *> LiveOut;
    auto LiveInto = [&](const llvm::BasicBlock *BB) {
      if (BB == Home || !LiveIn.insert(BB)) return;
      for (const llvm::BasicBlock *Pred : llvm::predecessors(BB)) {
        if (Reachable.contains(Pred)) LiveOut.insert(Pred);
      }
    };
    for (const llvm::Use &U : Def.uses()) {
      const auto *User = llvm::cast<llvm::Instruction>(U.getUser());
      if (const auto *Phi = llvm::dyn_cast<llvm::PHINode>(User)) {
        const llvm::BasicBlock *From = Phi->getIncomingBlock(U);
        if (Reachable.contains(From)) LiveOut.insert(From);
      } else if (Reachable.contains(User->getParent())) {
        Inside[User->getParent()].insert(User);
        LiveInto(User->getParent());
      }
    }
    for (size_t Next = 0; Next != LiveOut.size(); ++Next) {
      LiveInto(LiveOut[Next]);
    }
    llvm::SetVector<const llvm::BasicBlock *> Blocks = LiveIn;
    Blocks.insert(Home);
    for (const llvm::BasicBlock *BB : Blocks) {
      if (InBlock.lookup(BB) == 0) continue;
      // From the end of the block.
      bool Live = LiveOut.contains(BB);
      auto Uses = Inside.find(BB);
      for (const llvm::Instruction &I : llvm::reverse(*BB)) {
        if (&I == &Def) break;
        const auto *Call = llvm::dyn_cast<llvm::CallBase>(&I);
        if (Live && Call && IsSafepoint(*Call)) {
          Across.push_back(const_cast<llvm::CallBase *>(Call));
        }
        if (Uses != Inside.end() && Uses->second.contains(&I)) Live = true;
      }
    }
    return Across;
  }
};

} // namespace helix

#endif // SCALANATIVE_HELIX_ADDRESS_BITS_H

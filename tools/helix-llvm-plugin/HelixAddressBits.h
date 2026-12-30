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
// place of the object: the address with something added to it, taken from
// something, shifted, or as an index into a table. What no longer does is a
// value of the program like any other and is computed once, or two parts of a
// loop could disagree about it: the number of elements ahead of an aligned
// address, a distance, a hash. Which one it is depends on what the numbers it
// is computed from may be, on every path that leads to them. The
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
// the reference agrees with the number then, too. For a vector of numbers, that
// is the place of the object of each one.
//
// The same goes for a number of which it is not clear how it moves, such as the
// sum of two addresses: another one that is taken from it later may make it an
// address again. It takes the objects of all addresses it is computed from, up
// to a limit. Beyond that it is a hash, for which the place does not matter.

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
#include "llvm/IR/DerivedTypes.h"
#include "llvm/IR/Function.h"
#include "llvm/IR/IRBuilder.h"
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
    AnyLeft = passedAsPointer();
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
  // What a value may be: a number that moves with an object, one that moves the
  // other way, one that stays, or one that depends on where objects are in some
  // other way. It has the bits of all that it is on some path, and none as long
  // as nothing is known of it.
  enum Motion : unsigned {
    Unknown = 0,
    Along = 1,
    Against = 2,
    Fixed = 4,
    Unclear = 8
  };
  // Of the values that are computed from an address in any way.
  llvm::DenseMap<const llvm::Value *, unsigned> Motions;
  // Those that move and are computed from the addresses of references alone,
  // and not from a number that a PHI node merges. The collector does not update
  // them.
  ValueSet Derived;
  // Those that move and depend on a merged number, and the PHI nodes.
  llvm::SetVector<llvm::Instruction *> FromMerged;
  // Those of them that are computed from two numbers that both may move. When
  // both do, it is a distance or a hash, so they are not computed again. The
  // same goes for the smaller or the larger one of two, and for those of which
  // it is not clear how they move.
  ValueSet FromTwo;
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
  // How far to follow what a number is computed from.
  static constexpr unsigned MaxDepth = 6;
  // The instructions that one web of merged numbers may take.
  static constexpr unsigned MaxCopies = 64;

  static bool isReferenceType(const llvm::Type *Ty) {
    return Ty->isPointerTy() && Ty->getPointerAddressSpace() == 1;
  }

  // How many of the low bits of a number have been shifted out. That is the
  // least of what it is on any path, or `None` if it moves on none.
  static constexpr unsigned None = 64;
  using Phis = llvm::SmallPtrSet<const llvm::Value *, 4>;
  unsigned droppedBits(const llvm::Value *V, Phis &Seen, unsigned Depth) const {
    using namespace llvm::PatternMatch;
    if (!moves(motionOf(V))) return None;
    const llvm::Value *From;
    const llvm::APInt *Shift;
    if (match(V, m_Shr(m_Value(From), m_APInt(Shift)))) {
      return std::min<uint64_t>(None, Shift->getLimitedValue(None) +
                                          droppedBits(From, Seen, Depth));
    }
    if (match(V, m_ZExtOrSExt(m_Value(From))) ||
        match(V, m_Trunc(m_Value(From)))) {
      return droppedBits(From, Seen, Depth);
    }
    const auto *I = llvm::dyn_cast<llvm::Instruction>(V);
    bool IsPhi = I && llvm::isa<llvm::PHINode>(I);
    if (!I || (!IsPhi && !llvm::isa<llvm::BinaryOperator>(I) &&
               !llvm::isa<llvm::SelectInst>(I)) ||
        I->isShift()) {
      return 0;
    }
    // It is one of these, or something is added to it.
    if (IsPhi && !Seen.insert(I).second) return None;
    if (Depth == 0 || I->getNumOperands() > 8) return 0;
    unsigned Least = None;
    for (const llvm::Value *Of : I->operand_values()) {
      if (Of->getType() == I->getType())
        Least = std::min(Least, droppedBits(Of, Seen, Depth - 1));
    }
    return Least;
  }
  unsigned droppedBits(const llvm::Value *V) const {
    Phis Seen;
    unsigned Dropped = droppedBits(V, Seen, MaxDepth);
    return Dropped == None ? 0 : Dropped;
  }

  static bool moves(unsigned Kinds) {
    return Kinds & (Along | Against | Unclear);
  }

  static unsigned negated(unsigned Kinds) {
    return (Kinds & (Fixed | Unclear)) | (Kinds & Along ? Against : 0) |
           (Kinds & Against ? Along : 0);
  }

  // Of a sum. That of an address and of one that moves the other way is a
  // distance, and does not move.
  static unsigned added(unsigned A, unsigned B) {
    unsigned Kinds = 0;
    if (A & Fixed) Kinds |= B;
    if (B & Fixed) Kinds |= A;
    if (A & Along && B & Against) Kinds |= Fixed;
    if (A & Against && B & Along) Kinds |= Fixed;
    if (A & B & (Along | Against)) Kinds |= Unclear;
    if (A & Unclear && moves(B)) Kinds |= Unclear;
    if (B & Unclear && moves(A)) Kinds |= Unclear;
    return Kinds;
  }

  // Of a number of which it does not matter how much it is.
  static unsigned unclearIfMoves(unsigned Kinds) {
    return (Kinds & Fixed) | (moves(Kinds) ? Unclear : 0);
  }

  // Of a number that is shifted. One that is made larger than the address was
  // does not move by as much as the object does.
  unsigned shifted(const llvm::Instruction &I) const {
    using namespace llvm::PatternMatch;
    unsigned Kinds = motionOf(I.getOperand(0));
    if (moves(motionOf(I.getOperand(1)))) return Fixed;
    const llvm::APInt *By;
    if (I.getOpcode() == llvm::Instruction::Shl &&
        (!match(I.getOperand(1), m_APInt(By)) ||
         By->getLimitedValue(64) > droppedBits(I.getOperand(0)))) {
      return unclearIfMoves(Kinds);
    }
    return Kinds;
  }

  static unsigned lanesOf(const llvm::Type *Ty) {
    const auto *Vector = llvm::dyn_cast<llvm::FixedVectorType>(Ty);
    return Vector ? Vector->getNumElements() : 1;
  }

  unsigned motionOf(const llvm::Value *V) const {
    if (llvm::isa<llvm::UndefValue>(V)) return Unknown;
    if (isReferenceType(V->getType())) {
      return !llvm::isa<llvm::Constant>(V) && IsReference(V) ? Along : Fixed;
    }
    auto Known = Motions.find(V);
    return Known == Motions.end() ? unsigned(Fixed) : Known->second;
  }

  // Whether a number that is computed from an address may move with the object.
  // What is a reference again is updated by the collector.
  unsigned motionOfResult(const llvm::Instruction &I) const {
    using namespace llvm::PatternMatch;
    if (isReferenceType(I.getType())) return Fixed;
    // The compiler does not make any.
    if (llvm::isa<llvm::ScalableVectorType>(I.getType())) return Fixed;
    auto Operand = [&](unsigned N) { return motionOf(I.getOperand(N)); };
    if (isPointerToNumber(&I)) return Operand(0);
    const llvm::APInt *Mask;
    switch (I.getOpcode()) {
    case llvm::Instruction::PHI: {
      unsigned Kinds = 0;
      for (const llvm::Value *V : I.operand_values()) Kinds |= motionOf(V);
      return Kinds;
    }
    case llvm::Instruction::BitCast:
      // Several numbers in one.
      return lanesOf(I.getType()) < lanesOf(I.getOperand(0)->getType())
                 ? unclearIfMoves(Operand(0))
                 : Operand(0);
    case llvm::Instruction::IntToPtr:
    case llvm::Instruction::AddrSpaceCast:
    case llvm::Instruction::ZExt:
    case llvm::Instruction::SExt:
    case llvm::Instruction::Freeze:
    case llvm::Instruction::ExtractElement:
      return Operand(0);
    case llvm::Instruction::InsertElement:
    case llvm::Instruction::ShuffleVector:
      return Operand(0) | Operand(1);
    case llvm::Instruction::Select:
      return Operand(1) | Operand(2);
    case llvm::Instruction::Trunc:
      return I.getType()->getScalarSizeInBits() +
                         droppedBits(I.getOperand(0)) >=
                     MinAddressBits
                 ? Operand(0)
                 : unsigned(Fixed);
    case llvm::Instruction::Add:
    case llvm::Instruction::Or:
      return added(Operand(0), Operand(1));
    case llvm::Instruction::Sub:
      return added(Operand(0), negated(Operand(1)));
    case llvm::Instruction::Xor:
      if (match(I.getOperand(1), m_AllOnes())) return negated(Operand(0));
      return match(I.getOperand(1), m_SignMask()) ? Operand(0)
                                                  : unsigned(Fixed);
    case llvm::Instruction::Mul:
      return match(I.getOperand(1), m_APInt(Mask)) ? unclearIfMoves(Operand(0))
                                                   : unsigned(Fixed);
    case llvm::Instruction::Shl:
    case llvm::Instruction::LShr:
    case llvm::Instruction::AShr:
      return shifted(I);
    case llvm::Instruction::And:
      // The low bits alone say how the address is aligned.
      return match(&I, m_And(m_Value(), m_APInt(Mask))) &&
                     Mask->getActiveBits() + droppedBits(I.getOperand(0)) >=
                         MinAddressBits
                 ? Operand(0)
                 : unsigned(Fixed);
    case llvm::Instruction::GetElementPtr: {
      unsigned Kinds = Operand(0);
      for (unsigned N = 1; N != I.getNumOperands(); ++N)
        Kinds = added(Kinds, Operand(N));
      return Kinds;
    }
    case llvm::Instruction::Call: {
      const auto *Call = llvm::dyn_cast<llvm::IntrinsicInst>(&I);
      switch (Call ? Call->getIntrinsicID()
                   : llvm::Intrinsic::not_intrinsic) {
      case llvm::Intrinsic::usub_sat:
        return added(Operand(0), negated(Operand(1)));
      case llvm::Intrinsic::umin:
      case llvm::Intrinsic::umax:
      case llvm::Intrinsic::smin:
      case llvm::Intrinsic::smax:
        return Operand(0) | Operand(1);
      default:
        return Fixed;
      }
    }
    default:
      return Fixed;
    }
  }

  bool isFromTwo(const llvm::Instruction &I) const {
    if (llvm::isa<llvm::MinMaxIntrinsic>(I)) return true;
    if (motionOf(&I) & Unclear) return !llvm::isa<llvm::PHINode>(I);
    switch (I.getOpcode()) {
    case llvm::Instruction::PHI:
    case llvm::Instruction::Select:
    case llvm::Instruction::InsertElement:
    case llvm::Instruction::ShuffleVector:
      return false; // It is one of them.
    default:
      return llvm::count_if(I.operands(), [&](const llvm::Use &U) {
               return moves(motionOf(U.get()));
             }) > 1;
    }
  }

  // A value on a cycle depends on itself, so this goes on until nothing is
  // added any more. Each round only adds.
  void findMotions(llvm::ReversePostOrderTraversal<llvm::Function *> &Order) {
    llvm::SmallVector<llvm::Instruction *, 32> Work;
    auto Reach = [&](llvm::Instruction &I) {
      if (!isReferenceType(I.getType()) && !I.getType()->isVoidTy() &&
          Motions.insert({&I, Unknown}).second) {
        Work.push_back(&I);
      }
    };
    for (llvm::BasicBlock *BB : Order) {
      for (llvm::Instruction &I : *BB) {
        if (llvm::any_of(I.operands(), [&](const llvm::Use &U) {
              return isReferenceType(U->getType()) &&
                     motionOf(U.get()) != Fixed;
            }) &&
            moves(motionOfResult(I))) {
          Reach(I);
        }
      }
    }
    // Whatever is computed from one, up to where it cannot move for sure.
    while (!Work.empty()) {
      for (llvm::User *U : Work.pop_back_val()->users()) {
        switch (llvm::cast<llvm::Instruction>(U)->getOpcode()) {
        case llvm::Instruction::Load:
        case llvm::Instruction::Store:
        case llvm::Instruction::ICmp:
        case llvm::Instruction::Invoke:
          break;
        default:
          Reach(*llvm::cast<llvm::Instruction>(U));
        }
      }
    }
    if (Motions.empty()) return;
    for (bool Changed = true; Changed;) {
      Changed = false;
      for (llvm::BasicBlock *BB : Order) {
        for (llvm::Instruction &I : *BB) {
          auto Known = Motions.find(&I);
          if (Known == Motions.end()) continue;
          unsigned Kinds = Known->second | motionOfResult(I);
          Changed |= Kinds != Known->second;
          Known->second = Kinds;
        }
      }
    }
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
    findMotions(Order);
    if (Motions.empty()) return;
    for (llvm::BasicBlock *BB : Order) {
      for (llvm::Instruction &I : *BB) {
        if (!moves(Motions.lookup(&I))) continue;
        if (isFromTwo(I)) FromTwo.insert(&I);
        if (llvm::isa<llvm::PHINode>(I) || FromTwo.contains(&I) ||
            llvm::any_of(I.operands(), [&](const llvm::Use &U) {
              auto *From = llvm::dyn_cast<llvm::Instruction>(U.get());
              return From && FromMerged.contains(From);
            })) {
          FromMerged.insert(&I);
          continue;
        }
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
    Motions.clear();
    FromMerged.clear();
    FromTwo.clear();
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

  // Whether a call that is a safepoint takes a pointer that was made from a
  // number. Its object has to stay in place for as long as the call runs. That
  // of one that was made from a reference is found by its uses.
  bool passedAsPointer() const {
    auto IsPassed = [&](const llvm::Instruction *I) {
      return I->getType()->isPointerTy() &&
             llvm::any_of(
                 I->uses(),
                 [&](const llvm::Use &U) { return isArgument(U); }) &&
             isFromNumber(I);
    };
    return llvm::any_of(Nodes, IsPassed) || llvm::any_of(FromMerged, IsPassed);
  }

  bool isFromNumber(const llvm::Value *Pointer) const {
    llvm::SmallPtrSet<const llvm::Value *, 8> Seen;
    llvm::SmallVector<const llvm::Value *, 8> Work(1, Pointer);
    while (!Work.empty()) {
      const llvm::Value *V = Work.pop_back_val();
      if (!moves(motionOf(V)) || !Seen.insert(V).second) continue;
      // Neither a pointer nor what it is selected by.
      if (!V->getType()->isPtrOrPtrVectorTy()) return true;
      if (llvm::isa<llvm::AddrSpaceCastInst>(V)) continue;
      const auto *I = llvm::cast<llvm::Instruction>(V);
      for (const llvm::Value *Of : I->operand_values()) Work.push_back(Of);
    }
    return false;
  }

  bool isArgument(const llvm::Use &U) const {
    const auto *Call = llvm::dyn_cast<llvm::CallBase>(U.getUser());
    return Call && Call->isArgOperand(&U) && IsSafepoint(*Call);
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
  llvm::SmallPtrSet<const llvm::PHINode *, 16> Gone;
  llvm::SmallPtrSet<const llvm::PHINode *, 16> Tried;

  bool splitMerged() {
    if (FromMerged.empty()) return false;
    llvm::SmallPtrSet<llvm::Instruction *, 16> Needed =
        neededPastSafepoint(FromMerged);
    if (Needed.empty()) return false;
    for (llvm::Instruction *I : Needed) AnyLeft |= FromTwo.contains(I);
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
      if (FromTwo.contains(V)) return false;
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

  // The place of the object that the number moves with, or none. If it is not
  // clear how the number moves, those of the objects it is computed from.
  using PlaceList = llvm::SmallVector<llvm::Value *, 4>;
  static constexpr unsigned MaxPlaces = 4;
  llvm::DenseMap<llvm::Value *, PlaceList> Places;
  // Of a merged or selected reference, the one of the object it points into.
  llvm::DenseMap<llvm::Value *, llvm::Value *> Objects;

  // An address past the end of an object may be one in another region.
  static bool isOffset(const llvm::Value *V) {
    return isReferenceType(V->getType()) &&
           llvm::isa<llvm::GetElementPtrInst, llvm::BitCastInst>(V);
  }

  static bool mergesOffsets(llvm::PHINode *First) {
    PhiSet Web;
    Web.insert(First);
    for (unsigned Next = 0; Next != Web.size(); ++Next) {
      for (llvm::Value *V : Web[Next]->incoming_values()) {
        if (isOffset(V) || llvm::isa<llvm::SelectInst>(V)) return true;
        if (auto *Phi = llvm::dyn_cast<llvm::PHINode>(V)) Web.insert(Phi);
      }
    }
    return false;
  }

  llvm::Value *objectOf(llvm::Value *Ref) {
    while (isOffset(Ref)) Ref = llvm::cast<llvm::User>(Ref)->getOperand(0);
    if (!isReferenceType(Ref->getType())) return Ref;
    if (llvm::Value *Known = Objects.lookup(Ref)) return Known;
    if (auto *Select = llvm::dyn_cast<llvm::SelectInst>(Ref)) {
      llvm::Value *True = objectOf(Select->getTrueValue());
      llvm::Value *False = objectOf(Select->getFalseValue());
      llvm::Value *Object = llvm::IRBuilder<>(Select).CreateSelect(
          Select->getCondition(), True, False);
      Objects[Select] = Object;
      return Object;
    }
    auto *Phi = llvm::dyn_cast<llvm::PHINode>(Ref);
    if (!Phi) return Ref;
    if (!mergesOffsets(Phi)) {
      Objects[Phi] = Phi;
      return Phi;
    }
    unsigned Count = Phi->getNumIncomingValues();
    auto *Object = llvm::PHINode::Create(Phi->getType(), Count);
    Object->insertBefore(before(Phi));
    Objects[Phi] = Object;
    Objects[Object] = Object;
    // Edges of one block have to agree on the value.
    llvm::SmallDenseMap<llvm::BasicBlock *, llvm::Value *, 4> OfBlock;
    for (unsigned E = 0; E != Count; ++E) {
      llvm::Value *&In = OfBlock[Phi->getIncomingBlock(E)];
      if (!In) In = objectOf(Phi->getIncomingValue(E));
      Object->addIncoming(In, Phi->getIncomingBlock(E));
    }
    return Object;
  }

  llvm::Type *placeType(const llvm::Type *Of) const {
    llvm::Type *Word =
        F.getParent()->getDataLayout().getIntPtrType(F.getContext());
    const auto *Vector = llvm::dyn_cast<llvm::FixedVectorType>(Of);
    return Vector ? llvm::FixedVectorType::get(Word, Vector->getNumElements())
                  : Word;
  }

  static bool isNone(const llvm::Value *Place) {
    const auto *C = llvm::dyn_cast<llvm::Constant>(Place);
    return C && C->isNullValue();
  }

  // What is computed from two numbers moves with the object of one of them, and
  // with neither when both move.
  static llvm::Value *onlyOneOf(llvm::IRBuilder<> &B, llvm::Value *First,
                                llvm::Value *Second) {
    if (isNone(First)) return Second;
    if (isNone(Second)) return First;
    llvm::Value *None = llvm::Constant::getNullValue(First->getType());
    if (First == Second) return None;
    return B.CreateSelect(
        B.CreateIsNull(First), Second,
        B.CreateSelect(B.CreateIsNull(Second), First, None));
  }

  static void addPlace(PlaceList &Places, llvm::Value *Place) {
    if (!isNone(Place) && !llvm::is_contained(Places, Place) &&
        Places.size() != MaxPlaces) {
      Places.push_back(Place);
    }
  }

  // The places for the lanes of a number that are put together or taken apart.
  static PlaceList withLanes(llvm::IRBuilder<> &B, const PlaceList &Of,
                             llvm::Type *Ty) {
    PlaceList Places;
    unsigned To = lanesOf(Ty);
    for (llvm::Value *Place : Of) {
      unsigned From = lanesOf(Place->getType());
      if (Place->getType() == Ty) {
        addPlace(Places, Place);
      } else if (!Place->getType()->isVectorTy()) {
        addPlace(Places, B.CreateVectorSplat(To, Place));
      } else {
        // Each lane is cut into several, or takes one after the other.
        unsigned Each = std::max(From / To, 1u);
        for (unsigned Part = 0; Part != Each; ++Part) {
          if (!Ty->isVectorTy()) {
            addPlace(Places, B.CreateExtractElement(Place, uint64_t(Part)));
            continue;
          }
          llvm::SmallVector<int, 16> Lanes;
          for (unsigned N = 0; N != To; ++N)
            Lanes.push_back(N * From / To + Part);
          addPlace(Places, B.CreateShuffleVector(Place, Lanes));
        }
      }
    }
    return Places;
  }

  // One for each entry of the longer list, by what is done with two values.
  template <typename Fn>
  static PlaceList forEach(const PlaceList &First, const PlaceList &Second,
                           llvm::Type *FirstTy, llvm::Type *SecondTy, Fn Make) {
    PlaceList Places;
    for (size_t N = 0; N != std::max(First.size(), Second.size()); ++N) {
      addPlace(Places, Make(N < First.size()
                                ? First[N]
                                : llvm::Constant::getNullValue(FirstTy),
                            N < Second.size()
                                ? Second[N]
                                : llvm::Constant::getNullValue(SecondTy)));
    }
    return Places;
  }

  // `At` computes something from the value.
  PlaceList placesOf(llvm::Value *V, llvm::Instruction *At) {
    llvm::Type *Ty = placeType(V->getType());
    if (isReferenceType(V->getType())) {
      PlaceList Places;
      if (moves(motionOf(V)))
        addPlace(Places, llvm::IRBuilder<>(At).CreatePtrToInt(objectOf(V), Ty));
      return Places;
    }
    auto *I = llvm::dyn_cast<llvm::Instruction>(V);
    if (!I || (!Derived.contains(I) && !FromMerged.contains(I))) return {};
    auto Known = Places.find(I);
    if (Known != Places.end()) return Known->second;
    if (auto *Phi = llvm::dyn_cast<llvm::PHINode>(I)) {
      unsigned Count = Phi->getNumIncomingValues();
      PlaceList Merges;
      for (unsigned N = motionOf(Phi) & Unclear ? MaxPlaces : 1; N != 0; --N) {
        Merges.push_back(llvm::PHINode::Create(Ty, Count));
        llvm::cast<llvm::PHINode>(Merges.back())->insertBefore(before(Phi));
      }
      Places[I] = Merges; // It may be one of the values that it merges.
      for (unsigned E = 0; E != Count; ++E) {
        PlaceList In = placesOf(Phi->getIncomingValue(E), nullptr);
        In.resize(Merges.size(), llvm::Constant::getNullValue(Ty));
        for (unsigned N = 0; N != Merges.size(); ++N) {
          llvm::cast<llvm::PHINode>(Merges[N])
              ->addIncoming(In[N], Phi->getIncomingBlock(E));
        }
      }
      return Merges;
    }
    PlaceList Result = placesOfResult(*I, Ty);
    Places[I] = Result;
    return Result;
  }

  PlaceList placesOfResult(llvm::Instruction &I, llvm::Type *Ty) {
    llvm::IRBuilder<> B(&I);
    auto Operand = [&](unsigned N) { return placesOf(I.getOperand(N), &I); };
    auto Either = [&](llvm::Value *First) {
      return forEach(Operand(llvm::isa<llvm::SelectInst>(I) ? 1 : 0),
                     Operand(llvm::isa<llvm::SelectInst>(I) ? 2 : 1), Ty, Ty,
                     [&](llvm::Value *True, llvm::Value *False) {
                       return B.CreateSelect(First, True, False);
                     });
    };
    if (llvm::isa<llvm::SelectInst>(I)) return Either(I.getOperand(0));
    if (auto *MinMax = llvm::dyn_cast<llvm::MinMaxIntrinsic>(&I)) {
      return Either(B.CreateICmp(MinMax->getPredicate(), MinMax->getLHS(),
                                 MinMax->getRHS()));
    }
    switch (I.getOpcode()) {
    case llvm::Instruction::ExtractElement: {
      PlaceList Places;
      for (llvm::Value *Place : Operand(0))
        addPlace(Places, B.CreateExtractElement(Place, I.getOperand(1)));
      return Places;
    }
    case llvm::Instruction::InsertElement: {
      return forEach(Operand(0), Operand(1), Ty, Ty->getScalarType(),
                     [&](llvm::Value *Of, llvm::Value *One) {
                       return B.CreateInsertElement(Of, One, I.getOperand(2));
                     });
    }
    case llvm::Instruction::ShuffleVector: {
      llvm::Type *From = placeType(I.getOperand(0)->getType());
      return forEach(
          Operand(0), Operand(1), From, From,
          [&](llvm::Value *First, llvm::Value *Second) {
            return B.CreateShuffleVector(
                First, Second,
                llvm::cast<llvm::ShuffleVectorInst>(I).getShuffleMask());
          });
    }
    default:
      break;
    }
    // Where a number is added to in a loop, the last objects count.
    llvm::SmallVector<llvm::Value *, 4> Operands(I.operand_values());
    llvm::stable_sort(Operands, [&](llvm::Value *X, llvm::Value *Y) {
      return (motionOf(X) & Unclear) < (motionOf(Y) & Unclear);
    });
    PlaceList Places;
    for (llvm::Value *Op : Operands) {
      for (llvm::Value *Place : withLanes(B, placesOf(Op, &I), Ty)) {
        if (motionOf(&I) & Unclear) {
          addPlace(Places, Place);
        } else {
          llvm::Value *Other =
              Places.empty() ? llvm::Constant::getNullValue(Ty) : Places[0];
          Places.assign(1, onlyOneOf(B, Other, Place));
        }
      }
    }
    return Places;
  }

  // The object that a number is computed from does not move at the safepoints
  // across which the number is live, or which take it as a pointer.
  void keepInPlace() {
    llvm::SmallVector<llvm::Instruction *, 16> Left;
    for (llvm::Instruction *I : Nodes) Left.push_back(I);
    for (llvm::Instruction *I : FromMerged) Left.push_back(I);
    for (llvm::Instruction *I : Left) {
      llvm::SmallVector<llvm::CallBase *, 8> Across = safepointsAcross(*I);
      if (!Across.empty()) ++Merged;
      if (I->getType()->isPointerTy()) {
        if (isFromNumber(I)) {
          for (const llvm::Use &U : I->uses()) {
            auto *User = llvm::cast<llvm::Instruction>(U.getUser());
            if (isArgument(U) && Reachable.contains(User->getParent()))
              Across.push_back(llvm::cast<llvm::CallBase>(User));
          }
        } else {
          // The object of a pointer that a call takes is pinned anyway.
          llvm::erase_if(Across, [&](llvm::CallBase *Call) {
            return llvm::is_contained(Call->args(), I);
          });
        }
      }
      if (Across.empty()) continue;
      PlaceList Of = placesOf(I, nullptr);
      for (llvm::CallBase *Call : Across) {
        for (llvm::Value *Place : Of) {
          if (!isNone(Place) && Pinned.insert({Call, Place}).second)
            pin(Call, Place);
        }
      }
    }
  }

  void pin(llvm::CallBase *Call, llvm::Value *Place) {
    if (!Place->getType()->isVectorTy()) {
      Pins.push_back({Call, llvm::WeakTrackingVH(Place)});
      return;
    }
    llvm::IRBuilder<> B(Call);
    for (unsigned N = 0; N != lanesOf(Place->getType()); ++N) {
      llvm::Value *One = B.CreateExtractElement(Place, uint64_t(N));
      if (!isNone(One)) Pins.push_back({Call, llvm::WeakTrackingVH(One)});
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

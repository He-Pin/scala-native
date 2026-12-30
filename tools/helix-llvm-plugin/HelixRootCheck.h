// SPDX-License-Identifier: Apache-2.0
//
// Copyright 2026 Scala Native Contributors
//
// An independent check of the statepoint rewrite, for tests: it runs on the
// finished code and shares no liveness, base or safepoint analysis with the
// plugin.
//
// A collection may happen at every `gc.statepoint` and move any object, so no
// address of an object may be read after a statepoint unless the statepoint
// wrote it down. The check follows every use back to the definition of its
// value and reports the use when a statepoint lies on the way:
//
//   ref  a `ptr addrspace(1)`. The value to read instead is its `gc.relocate`,
//        except for an object that the statepoint pins.
//   raw  a plain pointer or an integer computed from a reference. It stays
//        valid when the statepoint pins the object, see HelixPins.h.
//   i32  a compressed reference, encoded or read before the statepoint.
//
// A collection moves an address by the distance that its base moves, so the
// base that a statepoint records has to be the start of the same object:
//
//   base  a base that is computed as a field of an object, or that misses an
//         object which the address can point into.
//
// Null and static objects do not move, so a comparison with a constant is no
// use. Calls that were wrongly taken for leaves are out of its sight.

#ifndef SCALANATIVE_HELIX_ROOT_CHECK_H
#define SCALANATIVE_HELIX_ROOT_CHECK_H

#include "HelixPins.h"

#include "llvm/ADT/DenseMap.h"
#include "llvm/ADT/DenseSet.h"
#include "llvm/ADT/DepthFirstIterator.h"
#include "llvm/ADT/SmallPtrSet.h"
#include "llvm/ADT/SmallVector.h"
#include "llvm/Analysis/ValueTracking.h"
#include "llvm/IR/CFG.h"
#include "llvm/IR/Constants.h"
#include "llvm/IR/Function.h"
#include "llvm/IR/InstIterator.h"
#include "llvm/IR/Instructions.h"
#include "llvm/IR/IntrinsicInst.h"
#include "llvm/IR/PatternMatch.h"
#include "llvm/IR/Statepoint.h"
#include "llvm/Support/raw_ostream.h"

namespace helix {

// On a load of a compressed reference whose type only has static objects,
// which nothing else in the IR tells once its decoding is inlined.
inline constexpr const char *kFixedMetadata = "helix.fixed";

inline void markFixed(llvm::Value *Compressed) {
  if (auto *L = llvm::dyn_cast<llvm::LoadInst>(Compressed)) {
    L->setMetadata(kFixedMetadata, llvm::MDNode::get(L->getContext(), {}));
  }
}

// The compiler writes the decoding of such a reference out where the others
// still call a helper. So before those are inlined, what `F` decodes itself has
// a type of that kind.
inline void markFixedDecodes(llvm::Function &F) {
  using namespace llvm;
  for (Instruction &I : instructions(F)) {
    if (!isa<IntToPtrInst>(I)) continue;
    SmallVector<Value *, 8> Work{I.getOperand(0)};
    SmallPtrSet<Value *, 8> Seen;
    while (!Work.empty()) {
      auto *Cur = dyn_cast<Instruction>(Work.pop_back_val());
      if (!Cur || !Seen.insert(Cur).second) continue;
      if (isa<LoadInst>(Cur) && Cur->getType()->isIntegerTy(32)) {
        markFixed(Cur);
      } else if (isa<BinaryOperator, CastInst, PHINode, SelectInst>(Cur)) {
        Work.append(Cur->op_begin(), Cur->op_end());
      }
    }
  }
}

class RootCheck {
public:
  explicit RootCheck(llvm::Function &F) : F(F) {}

  // How many values were followed, by kind: a check that follows none would
  // find nothing either.
  unsigned Refs = 0, Raws = 0, Compresseds = 0, Bases = 0;
  bool AnyStatepoint = false;

  // The number of reads of an address that a statepoint left behind.
  unsigned run(llvm::raw_ostream &OS) {
    using namespace llvm;
    for (BasicBlock *BB : depth_first(&F.getEntryBlock())) {
      Reachable.insert(BB);
      for (Instruction &I : *BB) {
        AnyStatepoint |= isa<GCStatepointInst>(I);
      }
    }
    if (!AnyStatepoint) return 0;

    for (Argument &A : F.args()) classify(&A);
    for (BasicBlock &BB : F) {
      if (!Reachable.count(&BB)) continue;
      for (Instruction &I : BB) classify(&I);
    }
    followRawValues();
    followCompressed();

    unsigned Found = 0;
    for (auto &[V, K] : Tracked) {
      (K == Ref ? Refs : K == Raw ? Raws : Compresseds)++;
      for (Use &U : V->uses()) {
        const Instruction *Left = leftBehindBy(U, K);
        if (!Left || comparesOldOnly(U)) continue;
        Found++;
        OS << "[HelixSP ROOT CHECK] fn=" << F.getName() << " kind=" << name(K)
           << "\n  value:     " << *V << "\n  statepoint:" << *Left
           << "\n  use:       " << *U.getUser() << "\n";
        if (K != Compressed) {
          for (Value *O : origins(V)) OS << "  origin:    " << *O << "\n";
          for (Value *O : Pins.lookup(cast<GCStatepointInst>(Left))) {
            OS << "  pinned:    " << *O << "\n";
          }
        }
      }
    }
    return Found + checkBases(OS);
  }

private:
  enum Kind { Ref, Raw, Compressed };

  static const char *name(Kind K) {
    return K == Ref ? "ref" : K == Raw ? "raw" : "i32";
  }

  // A number as wide as an address.
  bool isWord(const llvm::Type *T) const {
    const llvm::DataLayout &DL = F.getParent()->getDataLayout();
    return T->isIntegerTy(DL.getPointerSizeInBits());
  }

  // A reference, or a vector or struct that holds one.
  static bool isRefType(llvm::Type *T) {
    using namespace llvm;
    if (auto *S = dyn_cast<StructType>(T)) {
      return any_of(S->elements(), isRefType);
    }
    if (auto *A = dyn_cast<ArrayType>(T)) return isRefType(A->getElementType());
    T = T->getScalarType();
    return T->isPointerTy() && T->getPointerAddressSpace() == 1;
  }

  // Whether the address in `G` is made from a reference. One made from a plain
  // address alone, like an object found from its lock word, may be its start.
  static bool isOnReference(llvm::GetElementPtrInst *G) {
    using namespace llvm;
    SmallVector<Value *, 8> Work{G->getPointerOperand()};
    SmallPtrSet<Value *, 8> Seen;
    while (!Work.empty()) {
      Value *Cur = Work.pop_back_val();
      if (!Seen.insert(Cur).second) continue;
      if (isRefType(Cur->getType())) return true;
      if (auto *I = dyn_cast<Instruction>(Cur)) addressOperands(I, Work);
    }
    return false;
  }

  // A field of an object that can move and that `V` is on some path, or null.
  llvm::Value *fieldIn(llvm::Value *V) {
    using namespace llvm;
    SmallVector<Value *, 8> Work{V};
    SmallPtrSet<Value *, 8> Seen;
    while (!Work.empty()) {
      Value *Cur = Work.pop_back_val();
      if (!Seen.insert(Cur).second || isFixed(Cur)) continue;
      if (auto *R = dyn_cast<GCRelocateInst>(Cur)) {
        Work.push_back(R->getDerivedPtr());
      } else if (auto *G = dyn_cast<GetElementPtrInst>(Cur)) {
        if (!G->hasAllZeroIndices() && isOnReference(G)) return G;
        if (G->hasAllZeroIndices()) Work.push_back(G->getPointerOperand());
      } else if (isMerge(Cur) || isa<BitCastInst>(Cur) ||
                 isa<AddrSpaceCastInst>(Cur)) {
        addressOperands(cast<Instruction>(Cur), Work);
      }
    }
    return nullptr;
  }

  unsigned checkBases(llvm::raw_ostream &OS) {
    using namespace llvm;
    unsigned Found = 0;
    for (Instruction &I : instructions(F)) {
      auto *R = dyn_cast<GCRelocateInst>(&I);
      if (!R || isPinRelocation(R) || !Reachable.count(I.getParent())) continue;
      Bases++;
      Value *Base = R->getBasePtr(), *Derived = R->getDerivedPtr();
      Value *Wrong = fieldIn(Base);
      if (!Wrong && Base != Derived) {
        Pairs Assumed;
        if (!sameObject(Derived, Base, Assumed)) Wrong = objectOf(Derived);
      }
      if (!Wrong) continue;
      Found++;
      OS << "[HelixSP ROOT CHECK] fn=" << F.getName() << " kind=base"
         << "\n  value:     " << *Derived << "\n  base:      " << *Base
         << "\n  because of:" << *Wrong << "\n";
    }
    return Found;
  }

  // The operands that the address in `I` is made of.
  static void addressOperands(const llvm::Instruction *I,
                              llvm::SmallVectorImpl<llvm::Value *> &Out) {
    using namespace llvm;
    if (auto *C = dyn_cast<CastInst>(I)) {
      Out.push_back(C->getOperand(0));
    } else if (auto *G = dyn_cast<GetElementPtrInst>(I)) {
      Out.push_back(const_cast<llvm::Value *>(G->getPointerOperand()));
    } else if (auto *P = dyn_cast<PHINode>(I)) {
      for (Value *In : P->incoming_values()) Out.push_back(In);
    } else if (auto *S = dyn_cast<SelectInst>(I)) {
      Out.push_back(const_cast<llvm::Value *>(S->getTrueValue()));
      Out.push_back(const_cast<llvm::Value *>(S->getFalseValue()));
    } else if (isa<FreezeInst>(I)) {
      Out.push_back(I->getOperand(0));
    } else if (auto *B = dyn_cast<BinaryOperator>(I)) {
      Out.push_back(B->getOperand(0));
      Out.push_back(B->getOperand(1));
    }
  }

  // Whether `V` is, for all its inputs, an address that never moves.
  bool isFixed(llvm::Value *V) {
    using namespace llvm;
    SmallVector<Value *, 8> Work{V};
    SmallPtrSet<Value *, 8> Seen;
    while (!Work.empty()) {
      Value *Cur = Work.pop_back_val();
      if (!Seen.insert(Cur).second || isa<Constant>(Cur) ||
          isa<AllocaInst>(Cur)) {
        continue;
      }
      auto *I = dyn_cast<Instruction>(Cur);
      if (!I) return false;
      size_t Before = Work.size();
      addressOperands(I, Work);
      if (Work.size() == Before) return false;
    }
    return true;
  }

  void classify(llvm::Value *V) {
    if (isRefType(V->getType()) && !V->use_empty() && !isFixed(V)) {
      Tracked[V] = Ref;
      Order.push_back(V);
    }
  }

  // A plain pointer or an address as an integer that comes from a reference.
  void followRawValues() {
    using namespace llvm;
    SmallVector<Value *, 32> Work(Order.begin(), Order.end());
    while (!Work.empty()) {
      Value *V = Work.pop_back_val();
      for (User *U : V->users()) {
        auto *I = dyn_cast<Instruction>(U);
        if (!I || !Reachable.count(I->getParent()) || Tracked.count(I)) {
          continue;
        }
        if (!I->getType()->isPointerTy() && !isWord(I->getType())) {
          continue;
        }
        // The difference of two addresses, a masked or shifted address (a card
        // index, a region number) is no address of the object.
        if (auto *B = dyn_cast<BinaryOperator>(I)) {
          if (B->getOpcode() != Instruction::Add &&
              B->getOpcode() != Instruction::Or) {
            continue;
          }
        }
        SmallVector<Value *, 4> Operands;
        addressOperands(I, Operands);
        if (!is_contained(Operands, V)) continue;
        if (auto *S = dyn_cast<SelectInst>(I)) {
          if (S->getCondition() == V) continue;
        }
        Tracked[I] = Raw;
        Work.push_back(I);
      }
    }
  }

  static bool isBoolMask(const llvm::Value *V) {
    auto *S = llvm::dyn_cast<llvm::SExtInst>(V);
    return S && S->getOperand(0)->getType()->isIntegerTy(1);
  }

  // Whether `V` is, on every path, the heap base that a reference is encoded
  // against.
  static bool isHeapBase(llvm::Value *V) {
    using namespace llvm;
    SmallVector<Value *, 4> Work{V};
    SmallPtrSet<Value *, 4> Seen;
    while (!Work.empty()) {
      Value *Cur = Work.pop_back_val();
      if (!Seen.insert(Cur).second) continue;
      if (auto *L = dyn_cast<LoadInst>(Cur)) {
        auto *G = dyn_cast<GlobalVariable>(
            getUnderlyingObject(L->getPointerOperand()));
        if (G && G->getName() == "scalanative_GC_helix_state") continue;
        return false;
      }
      // The choice between the bases of the heap and of the static objects can
      // be made with a mask.
      auto *B = dyn_cast<BinaryOperator>(Cur);
      if (B && (B->getOpcode() == Instruction::Xor ||
                B->getOpcode() == Instruction::And)) {
        for (Value *Part : B->operands()) {
          if (!isBoolMask(Part)) Work.push_back(Part);
        }
        continue;
      }
      if (!isMerge(Cur)) return false;
      addressOperands(cast<Instruction>(Cur), Work);
    }
    return true;
  }

  static bool isMerge(const llvm::Value *V) {
    using namespace llvm;
    return isa<PHINode>(V) || isa<SelectInst>(V) || isa<FreezeInst>(V);
  }

  // The value that `I` is one step of the encoding of, or null:
  // `trunc((ptrtoint(ref) - base) >> 3)`.
  static llvm::Value *encodedBy(llvm::Instruction *I) {
    using namespace llvm;
    using namespace llvm::PatternMatch;
    Value *From;
    if (match(I, m_Trunc(m_Value(From))) && I->getType()->isIntegerTy(32)) {
      return From;
    }
    if (match(I, m_LShr(m_Value(From), m_SpecificInt(3)))) return From;
    if (I->getOpcode() == Instruction::Sub && isHeapBase(I->getOperand(1))) {
      return I->getOperand(0);
    }
    return nullptr;
  }

  // Whether `V` is, on every path, the encoding of an object that never moves.
  static bool encodesFixed(llvm::Value *V) {
    using namespace llvm;
    SmallVector<Value *, 8> Work{V};
    SmallPtrSet<Value *, 8> Seen;
    while (!Work.empty()) {
      Value *Cur = Work.pop_back_val();
      if (isa<Constant>(Cur) || !Seen.insert(Cur).second) continue;
      auto *I = dyn_cast<Instruction>(Cur);
      if (!I) return false;
      if (I->getMetadata(kFixedMetadata)) continue;
      if (isMerge(I)) {
        addressOperands(I, Work);
      } else if (Value *From = encodedBy(I)) {
        Work.push_back(From);
      } else {
        return false;
      }
    }
    return true;
  }

  void trackCompressed(llvm::Value *V) {
    if (V->getType()->isIntegerTy(32) && !encodesFixed(V)) {
      Tracked.insert({V, Compressed});
    }
  }

  // The 32-bit values that a reference is encoded into, and those that are
  // decoded: `base + (zext(ref) << 3)`, or without a base.
  void followCompressed() {
    using namespace llvm;
    using namespace llvm::PatternMatch;
    SmallVector<Value *, 32> Work;
    SmallPtrSet<Value *, 32> Seen;
    for (auto &[V, K] : Tracked) {
      if (V->getType()->isIntegerTy(64)) Work.push_back(V);
    }
    while (!Work.empty()) {
      Value *V = Work.pop_back_val();
      if (!Seen.insert(V).second) continue;
      if (V->getType()->isIntegerTy(32)) trackCompressed(V);
      for (User *U : V->users()) {
        auto *I = dyn_cast<Instruction>(U);
        if (!I || !Reachable.count(I->getParent())) continue;
        if (encodedBy(I) == V || isMerge(I)) Work.push_back(I);
      }
    }
    Seen.clear();
    for (Instruction &I : instructions(F)) {
      if (!Reachable.count(I.getParent())) continue;
      Value *L, *R, *Ref;
      auto Decoded = m_Shl(m_ZExt(m_Value(Ref)), m_SpecificInt(3));
      if (isa<IntToPtrInst>(I)) {
        // A zero-based reference: the shift can be merged with others.
        SmallVector<Value *, 4> Addresses{I.getOperand(0)};
        SmallPtrSet<Value *, 8> Merged;
        while (!Addresses.empty()) {
          Value *A = Addresses.pop_back_val();
          if (match(A, Decoded)) {
            Work.push_back(Ref);
          } else if (auto *M = dyn_cast<Instruction>(A);
                     M && isMerge(M) && Merged.insert(M).second) {
            addressOperands(M, Addresses);
          }
        }
        continue;
      }
      if (!match(&I, m_Add(m_Value(L), m_Value(R)))) continue;
      if ((isHeapBase(L) && match(R, Decoded)) ||
          (isHeapBase(R) && match(L, Decoded))) {
        Work.push_back(Ref);
      }
    }
    while (!Work.empty()) {
      Value *V = Work.pop_back_val();
      if (isa<Constant>(V) || !Seen.insert(V).second) continue;
      trackCompressed(V);
      if (isMerge(V)) addressOperands(cast<Instruction>(V), Work);
    }
  }

  // The references and unknown pointers that the address `V` comes from.
  const llvm::SmallPtrSet<llvm::Value *, 4> &origins(llvm::Value *V) {
    using namespace llvm;
    auto It = Origins.find(V);
    if (It != Origins.end()) return It->second;
    SmallPtrSet<Value *, 4> Result;
    SmallVector<Value *, 8> Work{V};
    SmallPtrSet<Value *, 8> Seen;
    while (!Work.empty()) {
      Value *Cur = Work.pop_back_val();
      if (isa<Constant>(Cur) || !Seen.insert(Cur).second) continue;
      auto *I = dyn_cast<Instruction>(Cur);
      if (auto *R = dyn_cast_or_null<GCRelocateInst>(I)) {
        // The object of a pin stays where it is, so both names are equal.
        Work.push_back(R->getDerivedPtr());
        continue;
      }
      size_t Before = Work.size();
      if (I) addressOperands(I, Work);
      if (Work.size() == Before) Result.insert(Cur);
    }
    return Origins[V] = Result;
  }

  // A plain pointer read from memory that never becomes a reference, such as
  // the address in a direct buffer.
  static bool isForeign(const llvm::Value *V) {
    using namespace llvm;
    return isa<LoadInst>(V) && !isRefType(V->getType()) &&
           V->getType()->isPointerTy() &&
           none_of(V->users(), [](const User *U) {
             return isa<AddrSpaceCastInst>(U) || isPointerToNumber(U);
           });
  }

  // The low bit that tells the runtime a root is a pin, see HelixPins.h. The
  // pinned address is not tracked when it was read as a plain pointer.
  static bool isMark(const llvm::Instruction *I) {
    using namespace llvm;
    auto *Bit = dyn_cast<ConstantInt>(I->getOperand(1));
    return I->getOpcode() == Instruction::Or && Bit && Bit->isOne();
  }

  // `V` without the steps that stay in its object.
  llvm::Value *objectOf(llvm::Value *V) {
    using namespace llvm;
    for (unsigned Steps = 0; Steps < 1000; Steps++) {
      auto *I = dyn_cast<Instruction>(V);
      if (!I) break;
      if (auto *R = dyn_cast<GCRelocateInst>(I)) {
        // Each statepoint on the way of a value is asked on its own, so both
        // names of an object that stays where it is are as good.
        V = R->getDerivedPtr();
      } else if (isa<BinaryOperator>(I)) {
        const bool First = Tracked.count(I->getOperand(0));
        if (First != bool(Tracked.count(I->getOperand(1)))) {
          V = I->getOperand(First ? 0 : 1);
        } else if (!First && isMark(I)) {
          V = I->getOperand(0);
        } else {
          break;
        }
      } else if (isa<CastInst>(I) || isa<GetElementPtrInst>(I) ||
                 isa<FreezeInst>(I)) {
        V = I->getOperand(0);
      } else if (Value *Only = onlyInput(I)) {
        V = Only;
      } else {
        break;
      }
    }
    return V;
  }

  // The one value that a PHI node merges with itself, or null: an object that
  // is relocated in a loop, for one.
  static llvm::Value *onlyInput(llvm::Instruction *I) {
    using namespace llvm;
    auto *P = dyn_cast<PHINode>(I);
    if (!P) return nullptr;
    Value *Only = nullptr;
    for (Value *In : P->incoming_values()) {
      for (unsigned Steps = 0; Steps < 1000; Steps++) {
        if (auto *R = dyn_cast<GCRelocateInst>(In)) {
          In = R->getDerivedPtr();
        } else if (auto *G = dyn_cast<GetElementPtrInst>(In)) {
          In = G->getPointerOperand();
        } else if (isa<FreezeInst>(In) || isa<CastInst>(In)) {
          In = cast<Instruction>(In)->getOperand(0);
        } else {
          break;
        }
      }
      if (In == P || In == Only) continue;
      if (Only) return nullptr;
      Only = In;
    }
    return Only;
  }

  using Pairs = llvm::SmallDenseSet<std::pair<llvm::Value *, llvm::Value *>, 8>;

  // Whether `V` points into the object of `Pin` on every path: the plugin
  // builds the object of a merged pointer as a merge of its own.
  bool sameObject(llvm::Value *V, llvm::Value *Pin, Pairs &Assumed) {
    using namespace llvm;
    V = objectOf(V);
    Pin = objectOf(Pin);
    if (V == Pin || isa<Constant>(V) || isForeign(V)) return true;
    if (!Assumed.insert({V, Pin}).second) return true;
    auto *P = dyn_cast<PHINode>(V), *Q = dyn_cast<PHINode>(Pin);
    if (P && Q && P->getParent() == Q->getParent()) {
      return all_of(P->blocks(), [&](BasicBlock *BB) {
        return sameObject(P->getIncomingValueForBlock(BB),
                          Q->getIncomingValueForBlock(BB), Assumed);
      });
    }
    auto *S = dyn_cast<SelectInst>(V), *T = dyn_cast<SelectInst>(Pin);
    if (S && T && S->getCondition() == T->getCondition()) {
      return sameObject(S->getTrueValue(), T->getTrueValue(), Assumed) &&
             sameObject(S->getFalseValue(), T->getFalseValue(), Assumed);
    }
    if (Value *Object = T ? decodedUnlessNull(T) : nullptr) {
      return sameObject(V, Object, Assumed);
    }
    if (P) {
      return all_of(P->incoming_values(), [&](Value *In) {
        return sameObject(In, Pin, Assumed);
      });
    }
    return S && sameObject(S->getTrueValue(), Pin, Assumed) &&
           sameObject(S->getFalseValue(), Pin, Assumed);
  }

  // The sum in `S`, a compressed reference that is decoded with a base and that
  // is null where the compressed one is zero. The sum is the base itself there,
  // the address of no object, so it stands for the same object as `S`.
  static llvm::Value *decodedUnlessNull(llvm::SelectInst *S) {
    using namespace llvm;
    auto *C = dyn_cast<ICmpInst>(S->getCondition());
    if (!C || !C->isEquality() || !isNullConstant(C->getOperand(1))) {
      return nullptr;
    }
    const bool NullIfTrue = C->getPredicate() == ICmpInst::ICMP_EQ;
    if (!isNullConstant(NullIfTrue ? S->getTrueValue() : S->getFalseValue())) {
      return nullptr;
    }
    Value *Sum = NullIfTrue ? S->getFalseValue() : S->getTrueValue();
    Value *V = Sum;
    while (isa<CastInst>(V)) V = cast<Instruction>(V)->getOperand(0);
    auto *Add = dyn_cast<BinaryOperator>(V);
    if (!Add || Add->getOpcode() != Instruction::Add) return nullptr;
    for (unsigned K = 0; K < 2; K++) {
      auto *Scaled = dyn_cast<BinaryOperator>(Add->getOperand(K));
      if (Scaled && Scaled->getOpcode() == Instruction::Shl &&
          isHeapBase(Add->getOperand(1 - K)) &&
          withoutExtension(Scaled->getOperand(0)) ==
              withoutExtension(C->getOperand(0))) {
        return Sum;
      }
    }
    return nullptr;
  }

  static bool isNullConstant(const llvm::Value *V) {
    auto *C = llvm::dyn_cast<llvm::Constant>(V);
    return C && C->isNullValue();
  }

  static llvm::Value *withoutExtension(llvm::Value *V) {
    auto *Z = llvm::dyn_cast<llvm::ZExtInst>(V);
    return Z ? Z->getOperand(0) : V;
  }

  bool isPinnedAt(llvm::Value *V, const llvm::GCStatepointInst *SP) {
    using namespace llvm;
    auto Known = PinnedAt.find({V, SP});
    if (Known != PinnedAt.end()) return Known->second;
    auto It = Pins.find(SP);
    if (It == Pins.end()) {
      SmallPtrSet<Value *, 8> Pinned;
      for (const GCRelocateInst *R : SP->getGCRelocates()) {
        if (isPinRelocation(R)) Pinned.insert(objectOf(R->getDerivedPtr()));
      }
      It = Pins.insert({SP, Pinned}).first;
    }
    bool All = true;
    SmallVector<Value *, 8> Work{V};
    SmallPtrSet<Value *, 8> Seen;
    while (All && !Work.empty()) {
      Value *Cur = objectOf(Work.pop_back_val());
      if (isa<Constant>(Cur) || isForeign(Cur) || !Seen.insert(Cur).second ||
          any_of(It->second, [&](Value *Pin) {
            Pairs Assumed;
            return sameObject(Cur, Pin, Assumed);
          })) {
        continue;
      }
      All = isMerge(Cur) && !isa<FreezeInst>(Cur);
      if (All) addressOperands(cast<Instruction>(Cur), Work);
    }
    return PinnedAt[{V, SP}] = All;
  }

  // Whether an address held as an integer goes on from `I` to memory, to a
  // call or back to a pointer. Comparisons and distances of two addresses do
  // not count: those that the compiler makes, to test arrays for an overlap,
  // stay right for two old addresses, and classes do not move.
  static bool becomesAddress(const llvm::Instruction *I) {
    using namespace llvm;
    SmallVector<const Instruction *, 8> Work{I};
    SmallPtrSet<const Instruction *, 8> Seen;
    while (!Work.empty()) {
      const Instruction *Cur = Work.pop_back_val();
      if (!Seen.insert(Cur).second || Cur->getOpcode() == Instruction::Sub ||
          (Cur != I && isa<ICmpInst>(Cur))) {
        continue;
      }
      if (!isa<PHINode>(Cur) && !isa<SelectInst>(Cur) &&
          !isa<FreezeInst>(Cur) && !isa<BinaryOperator>(Cur)) {
        return true;
      }
      for (const User *U : Cur->users()) Work.push_back(cast<Instruction>(U));
    }
    return false;
  }

  // Whether `U` compares an address held as an integer with one that is as old
  // or that is none.
  bool comparesOldOnly(llvm::Use &U) {
    using namespace llvm;
    auto *C = dyn_cast<ICmpInst>(U.getUser());
    if (!C || !isWord(U->getType())) return false;
    Use &Other = C->getOperandUse(1 - U.getOperandNo());
    auto It = Tracked.find(Other.get());
    return It == Tracked.end() || leftBehindBy(Other, It->second);
  }

  // The statepoint between the definition of the value and its use `U`.
  const llvm::Instruction *leftBehindBy(llvm::Use &U, Kind K) {
    using namespace llvm;
    auto *User = dyn_cast<Instruction>(U.getUser());
    if (!User) return nullptr;
    if (auto *C = dyn_cast<ICmpInst>(User)) {
      if (isa<Constant>(C->getOperand(1 - U.getOperandNo()))) return nullptr;
    }
    Value *V = U.get();
    if (isWord(V->getType()) && !becomesAddress(User)) return nullptr;

    SmallVector<const BasicBlock *, 16> Work;
    SmallPtrSet<const BasicBlock *, 16> Seen;
    const Instruction *From = User->getPrevNode();
    const BasicBlock *Start = User->getParent();
    if (auto *P = dyn_cast<PHINode>(User)) {
      Start = P->getIncomingBlock(U);
      From = Start->getTerminator();
      Seen.insert(Start);
    }
    if (!Reachable.count(Start)) return nullptr;
    if (scan(Start, From, V, K, Work)) return LastStatepoint;
    while (!Work.empty()) {
      const BasicBlock *BB = Work.pop_back_val();
      if (!Reachable.count(BB) || !Seen.insert(BB).second) continue;
      if (scan(BB, BB->getTerminator(), V, K, Work)) return LastStatepoint;
    }
    return nullptr;
  }

  // Walks from `I` up to the start of `BB`, and queues the blocks before it
  // unless it meets the definition. True for a statepoint that moves `V`.
  bool scan(const llvm::BasicBlock *BB, const llvm::Instruction *I,
            llvm::Value *V, Kind K,
            llvm::SmallVectorImpl<const llvm::BasicBlock *> &Work) {
    using namespace llvm;
    for (; I; I = I->getPrevNode()) {
      if (I == V) return false;
      auto *SP = dyn_cast<GCStatepointInst>(I);
      if (SP && !(K != Compressed && isPinnedAt(V, SP))) {
        LastStatepoint = I;
        return true;
      }
    }
    for (const BasicBlock *Pred : predecessors(BB)) Work.push_back(Pred);
    return false;
  }

  llvm::Function &F;
  const llvm::Instruction *LastStatepoint = nullptr;
  llvm::SmallPtrSet<const llvm::BasicBlock *, 32> Reachable;
  llvm::SmallVector<llvm::Value *, 32> Order;
  llvm::DenseMap<llvm::Value *, Kind> Tracked;
  llvm::DenseMap<llvm::Value *, llvm::SmallPtrSet<llvm::Value *, 4>> Origins;
  llvm::DenseMap<const llvm::GCStatepointInst *,
                 llvm::SmallPtrSet<llvm::Value *, 8>>
      Pins;
  llvm::DenseMap<std::pair<llvm::Value *, const llvm::GCStatepointInst *>, bool>
      PinnedAt;
};

} // namespace helix

#endif // SCALANATIVE_HELIX_ROOT_CHECK_H

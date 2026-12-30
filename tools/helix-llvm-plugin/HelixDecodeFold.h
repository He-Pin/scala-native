// SPDX-License-Identifier: Apache-2.0
//
// Copyright 2026 Scala Native Contributors
//
// Shorter paths for compressed references that were just read: null tests and
// stores of them use the 32-bit value itself.
//
// A compressed reference C decodes to `C == 0 ? null : base + C * 8`. Code
// that follows a reference tests it for null first, so the select is work on
// the latency path of every pointer step: load, scale, add, select, test. The
// test can read C instead, and where it says "not null" the plain sum
// `base + C * 8` is the reference:
//
//     %p = select (icmp eq C, 0), null, %sum       %c = icmp eq C, 0
//     %n = icmp eq %p, null                 ==>    br %c, null, some
//     br %n, null, some                          some:
//   some: use(%p)                                  use(%sum)
//
// In the same way, a reference that is stored where it was not changed is
// stored as the value that was read, not decoded and encoded again.
//
// The decode usually meets the result of the load barrier's slow path in a
// PHI node before it is tested. Then the PHI node is split in two: one of the
// sums, and one of integers that are zero exactly when the reference is null
// (C itself, or the pointer of the slow path). For a store, a PHI node joins
// the compressed values, and only the slow path has to encode.
//
// What then still needs the decoded reference with its select is mostly the
// slow path of a barrier, so the select moves there. The sum on the fast path
// becomes one address computation once the heap base is in a register, so its
// load moves out of small loops.
//
// This has to run after the statepoints are in place. For C == 0 the sum is
// the heap base, which is no object, so it must not be reported to the
// collector; and the integers must not keep a reference across a safepoint.
// Both hold here. The sum only replaces uses behind the "not null" edge,
// where it equals the decoded reference, and after the rewrite no path from a
// reference to one of its uses crosses a statepoint, unless the object is
// pinned and does not move. The integer of a test is only compared with zero,
// and a collection never turns a reference into null or null into a reference.

#ifndef SCALANATIVE_HELIX_DECODE_FOLD_H
#define SCALANATIVE_HELIX_DECODE_FOLD_H

#include "HelixLlvmCompat.h"

#include "llvm/ADT/DenseMap.h"
#include "llvm/ADT/MapVector.h"
#include "llvm/ADT/SetVector.h"
#include "llvm/ADT/SmallPtrSet.h"
#include "llvm/ADT/SmallVector.h"
#include "llvm/Analysis/LoopInfo.h"
#include "llvm/IR/CFG.h"
#include "llvm/IR/Constants.h"
#include "llvm/IR/Dominators.h"
#include "llvm/IR/Function.h"
#include "llvm/IR/IRBuilder.h"
#include "llvm/IR/InstIterator.h"
#include "llvm/IR/Instructions.h"
#include "llvm/IR/PatternMatch.h"
#include "llvm/IR/ValueHandle.h"
#include "llvm/Transforms/Utils/BasicBlockUtils.h"
#include "llvm/Transforms/Utils/Local.h"
#include "llvm/Transforms/Utils/LoopSimplify.h"

namespace helix {

struct DecodeFoldStats {
  unsigned Encodes = 0; // encodes that became the value that was read
  unsigned Tests = 0;   // null tests that read the compressed value
  unsigned Phis = 0;    // PHI nodes split on the way
  unsigned Sunk = 0;    // decodes left for cold paths only and moved there
  unsigned Bases = 0;   // reads of the heap base moved out of a loop

  bool any() const { return Encodes || Tests || Phis || Sunk || Bases; }
  void operator+=(const DecodeFoldStats &S) {
    Encodes += S.Encodes;
    Tests += S.Tests;
    Phis += S.Phis;
    Sunk += S.Sunk;
    Bases += S.Bases;
  }
};

class DecodeFold {
public:
  explicit DecodeFold(llvm::Function &Fn) : F(Fn), DT(Fn) {}

  DecodeFoldStats run() {
    foldEncodes();
    llvm::SmallVector<llvm::WeakTrackingVH, 16> Tests;
    for (llvm::Instruction &I : llvm::instructions(F)) {
      if (!DT.isReachableFromEntry(I.getParent()))
        continue;
      if (nullTestOperand(&I))
        Tests.push_back(&I);
    }
    for (llvm::WeakTrackingVH &VH : Tests) {
      auto *Cmp = llvm::dyn_cast_or_null<llvm::ICmpInst>(VH);
      llvm::Value *V = Cmp ? nullTestOperand(Cmp) : nullptr;
      if (!V)
        continue;
      if (auto *Phi = llvm::dyn_cast<llvm::PHINode>(V)) {
        foldPhi(Phi);
      } else if (Decode D = decodeOf(V)) {
        Decodes[V].Folded = true;
        rewriteUses(V, D.Key, D.Sum);
      }
    }
    llvm::LoopInfo LI(DT);
    sinkColdDecodes(LI);
    hoistBases(LI);
    return Stats;
  }

private:
  // `Ref` is null when `Key`, the zero-extended compressed value, is zero,
  // and equal to `Sum` otherwise.
  struct Decode {
    llvm::WeakTrackingVH Ref, Key, Sum;
    // Sum is Base + (Compressed << Shift).
    llvm::WeakTrackingVH Compressed, Base;
    uint64_t Shift = 0;
    bool Folded = false; // some null test reads the key now
    explicit operator bool() const { return Ref && Key && Sum; }
  };

  llvm::Function &F;
  llvm::DominatorTree DT;
  DecodeFoldStats Stats;
  llvm::MapVector<llvm::Value *, Decode> Decodes;
  llvm::SmallVector<llvm::WeakTrackingVH, 8> Dead;
  static constexpr unsigned kMaxPhis = 16;
  static constexpr unsigned kMaxColdBlocks = 8;
  static constexpr unsigned kMaxBases = 2;

  static bool isNull(const llvm::Value *V) {
    auto *C = llvm::dyn_cast<llvm::Constant>(V);
    return C && llvm::isa<llvm::ConstantPointerNull>(C->stripPointerCasts());
  }

  // The pointer that `I` compares with null for (in)equality.
  static llvm::Value *nullTestOperand(const llvm::Instruction *I) {
    auto *Cmp = llvm::dyn_cast<llvm::ICmpInst>(I);
    if (!Cmp || !Cmp->isEquality())
      return nullptr;
    llvm::Value *A = Cmp->getOperand(0), *B = Cmp->getOperand(1);
    if (isNull(A))
      std::swap(A, B);
    return isNull(B) && A->getType()->isPointerTy() &&
                   !llvm::isa<llvm::Constant>(A)
               ? A
               : nullptr;
  }

  // Fills in what the integer `Sum` is made of if it is a base and the scaled
  // `Compressed`.
  static bool splitSum(llvm::Value *Sum, llvm::Value *Compressed, Decode &D) {
    using namespace llvm::PatternMatch;
    llvm::Value *Key = nullptr, *Base = nullptr;
    llvm::ConstantInt *Shift = nullptr;
    if (!match(Sum, m_c_Add(m_Shl(m_Value(Key), m_ConstantInt(Shift)),
                            m_Value(Base))) ||
        (Key != Compressed && !match(Key, m_ZExt(m_Specific(Compressed))))) {
      return false;
    }
    D.Key = Key;
    D.Compressed = Compressed;
    D.Base = Base;
    D.Shift = Shift->getZExtValue();
    return true;
  }

  // The integer that the pointer `V` is made of, else null.
  static llvm::Value *integerOf(llvm::Value *V) {
    if (auto *Cast = llvm::dyn_cast<llvm::AddrSpaceCastInst>(V)) {
      V = Cast->getPointerOperand();
    }
    auto *Make = llvm::dyn_cast<llvm::IntToPtrInst>(V);
    return Make ? Make->getOperand(0) : nullptr;
  }

  // Recognizes both shapes of an inlined decode: the select that the
  // optimizer makes of the helper's body, and the body as it was written,
  // where the sum is masked with the sign-extended test.
  Decode decodeOf(llvm::Value *V) {
    using namespace llvm::PatternMatch;
    auto It = Decodes.find(V);
    // An entry with another reference is of a deleted instruction, whose
    // address `V` has got.
    if (It != Decodes.end() && (!It->second.Ref || It->second.Ref == V))
      return It->second;
    Decode D;
    auto *I = llvm::dyn_cast<llvm::Instruction>(V);
    if (I && I->getType()->isPointerTy()) {
      llvm::Value *Compressed = nullptr, *Int = nullptr, *Mask = nullptr;
#if LLVM_VERSION_MAJOR >= 20
      llvm::CmpPredicate Pred;
#else
      llvm::ICmpInst::Predicate Pred;
#endif
      if (auto *Sel = llvm::dyn_cast<llvm::SelectInst>(I)) {
        if (match(Sel->getCondition(),
                  m_ICmp(Pred, m_Value(Compressed), m_ZeroInt())) &&
            llvm::ICmpInst::isEquality(Pred)) {
          bool NullFirst = Pred == llvm::ICmpInst::ICMP_EQ;
          llvm::Value *Null =
              NullFirst ? Sel->getTrueValue() : Sel->getFalseValue();
          llvm::Value *Sum =
              NullFirst ? Sel->getFalseValue() : Sel->getTrueValue();
          if (isNull(Null) && (Int = integerOf(Sum))) {
            if (splitSum(Int, Compressed, D))
              D.Sum = Sum;
          }
        }
      } else if ((Int = integerOf(I)) &&
                 match(Int, m_c_And(m_Value(Int), m_SExt(m_Value(Mask)))) &&
                 match(Mask, m_ICmp(Pred, m_Value(Compressed), m_ZeroInt())) &&
                 Pred == llvm::ICmpInst::ICMP_NE) {
        if (splitSum(Int, Compressed, D)) {
          llvm::IRBuilder<> B(I);
          D.Sum = B.CreateAddrSpaceCast(
              B.CreateIntToPtr(Int, llvm::PointerType::get(F.getContext(), 0)),
              I->getType());
        }
      } else if (auto *Cast = llvm::dyn_cast<llvm::AddrSpaceCastInst>(I)) {
        if ((D = decodeOf(Cast->getPointerOperand()))) {
          llvm::IRBuilder<> B(I);
          D.Sum = B.CreateAddrSpaceCast(D.Sum, I->getType());
        }
        D.Folded = false;
      }
      D.Ref = D.Sum ? I : nullptr;
    }
    Decodes[V] = D;
    return D;
  }

  static llvm::Value *isZero(llvm::IRBuilder<> &B, llvm::Value *Key,
                             llvm::ICmpInst::Predicate Pred) {
    return B.CreateICmp(Pred, Key,
                        llvm::Constant::getNullValue(Key->getType()));
  }

  // The edges out of the null tests of `V` on which it is not null.
  llvm::SmallVector<llvm::BasicBlockEdge, 4> notNullEdges(llvm::Value *V) {
    llvm::SmallVector<llvm::BasicBlockEdge, 4> Edges;
    for (llvm::User *U : V->users()) {
      auto *Cmp = llvm::dyn_cast<llvm::ICmpInst>(U);
      if (!Cmp || nullTestOperand(Cmp) != V)
        continue;
      for (llvm::User *CU : Cmp->users()) {
        auto *BI = llvm::dyn_cast<llvm::Instruction>(CU);
        if (!BI || !BI->isTerminator() || BI->getNumSuccessors() != 2 ||
            !llvm::isa<llvm::BranchInst>(BI) ||
            BI->getSuccessor(0) == BI->getSuccessor(1)) {
          continue;
        }
        unsigned Succ = Cmp->getPredicate() == llvm::ICmpInst::ICMP_NE ? 0 : 1;
        Edges.emplace_back(BI->getParent(), BI->getSuccessor(Succ));
      }
    }
    return Edges;
  }

  bool behindAny(llvm::ArrayRef<llvm::BasicBlockEdge> Edges,
                 const llvm::Use &U) const {
    return llvm::any_of(Edges, [&](const llvm::BasicBlockEdge &E) {
      return DT.dominates(E, U);
    });
  }

  static llvm::Value *stripCast(llvm::Value *V) {
    auto *Cast = llvm::dyn_cast<llvm::AddrSpaceCastInst>(V);
    return Cast ? Cast->getPointerOperand() : V;
  }

  // `Result` is the compressed form of `Ref` under `Base` and `Shift`.
  struct Encode {
    llvm::Instruction *Result = nullptr;
    llvm::Value *Ref = nullptr;
    llvm::LoadInst *Base = nullptr;
    uint64_t Shift = 0;
    explicit operator bool() const { return Result; }
  };

  // Recognizes an inlined encode as the optimizer leaves it. The result is
  // the select of zero for a null reference if there is one.
  static Encode encodeAt(llvm::Instruction &I) {
    using namespace llvm::PatternMatch;
    Encode E;
    llvm::Value *Int = nullptr, *Base = nullptr;
    llvm::ConstantInt *Shift = nullptr;
    if (!I.getType()->isIntegerTy(32) ||
        !match(&I, m_Trunc(m_LShr(m_Sub(m_Value(Int), m_Value(Base)),
                                  m_ConstantInt(Shift)))) ||
        !isPointerToNumber(Int) || !isBaseLoad(Base)) {
      return E;
    }
    E.Ref = stripCast(llvm::cast<llvm::CastInst>(Int)->getOperand(0));
    E.Base = llvm::cast<llvm::LoadInst>(Base);
    E.Shift = Shift->getZExtValue();
    E.Result = &I;
    if (I.hasOneUse()) {
      auto *Sel = llvm::dyn_cast<llvm::SelectInst>(I.user_back());
      auto *Cmp =
          Sel ? llvm::dyn_cast<llvm::ICmpInst>(Sel->getCondition()) : nullptr;
      llvm::Value *Tested = Cmp ? nullTestOperand(Cmp) : nullptr;
      if (Tested && stripCast(Tested) == E.Ref) {
        bool NullFirst = Cmp->getPredicate() == llvm::ICmpInst::ICMP_EQ;
        llvm::Value *Null =
            NullFirst ? Sel->getTrueValue() : Sel->getFalseValue();
        llvm::Value *Rest =
            NullFirst ? Sel->getFalseValue() : Sel->getTrueValue();
        if (Rest == &I && match(Null, m_ZeroInt()))
          E.Result = Sel;
      }
    }
    return E;
  }

  // A reference that is read from one place and written to another is decoded
  // and encoded again, with the load barrier in between. On the barrier's fast
  // path the outcome is the value that was read, so only the slow path has to
  // encode. As above, no safepoint lies between the read and the write: behind
  // one, the reference that is encoded is the relocated one.
  void foldEncodes() {
    llvm::SmallVector<Encode, 8> Encodes;
    for (llvm::Instruction &I : llvm::instructions(F)) {
      if (!DT.isReachableFromEntry(I.getParent()))
        continue;
      if (Encode E = encodeAt(I))
        Encodes.push_back(E);
    }
    llvm::DenseMap<llvm::PHINode *, llvm::Value *> Known;
    for (Encode &E : Encodes) {
      auto *Phi = llvm::dyn_cast<llvm::PHINode>(E.Ref);
      if (!Phi)
        continue;
      llvm::Value *&Compressed = Known[Phi];
      if (!Compressed)
        Compressed = compressPhi(Phi, E);
      if (!Compressed)
        continue;
      E.Result->replaceAllUsesWith(Compressed);
      Stats.Encodes++;
    }
    // Another encode may be made of the same parts, so all of them go last.
    for (Encode &E : Encodes) {
      if (E.Result->use_empty())
        Dead.push_back(E.Result);
    }
    llvm::RecursivelyDeleteTriviallyDeadInstructionsPermissive(Dead);
    Dead.clear();
  }

  // The compressed form of `Phi`, which joins a decoded reference with what
  // the slow path of its load barrier returned; null if it joins others.
  llvm::Value *compressPhi(llvm::PHINode *Phi, const Encode &E) {
    bool AnyDecode = false;
    for (unsigned K = 0, N = Phi->getNumIncomingValues(); K != N; ++K) {
      llvm::Value *In = Phi->getIncomingValue(K);
      if (isNull(In))
        continue;
      if (Decode D = decodeOf(In)) {
        if (D.Shift != E.Shift || !D.Base || !isBaseLoad(D.Base) ||
            llvm::cast<llvm::LoadInst>(D.Base)->getPointerOperand() !=
                E.Base->getPointerOperand() ||
            D.Compressed->getType() != E.Result->getType()) {
          return nullptr;
        }
        AnyDecode = true;
        continue;
      }
      auto *Call = llvm::dyn_cast<llvm::CallInst>(stripCast(In));
      const llvm::Function *Callee = Call ? Call->getCalledFunction() : nullptr;
      if (!Callee || Callee->getName() != "scalanative_GC_helix_load_barrier" ||
          Call->getParent() != Phi->getIncomingBlock(K)) {
        return nullptr;
      }
    }
    if (!AnyDecode)
      return nullptr;
    llvm::Type *Ty = E.Result->getType();
    llvm::PHINode *New = llvm::IRBuilder<>(Phi).CreatePHI(
        Ty, Phi->getNumIncomingValues(), "ref.compressed");
    for (unsigned K = 0, N = Phi->getNumIncomingValues(); K != N; ++K) {
      llvm::Value *In = Phi->getIncomingValue(K);
      llvm::BasicBlock *From = Phi->getIncomingBlock(K);
      llvm::Value *C = nullptr;
      if (int Prior = New->getBasicBlockIndex(From); Prior >= 0) {
        C = New->getIncomingValue(Prior); // another edge from the same block
      } else if (isNull(In)) {
        C = llvm::Constant::getNullValue(Ty);
      } else if (Decode D = decodeOf(In)) {
        C = D.Compressed;
        Decodes[In].Folded = true;
      } else {
        llvm::IRBuilder<> B(From->getTerminator());
        llvm::Value *Raw = stripCast(In);
        llvm::Value *Base = B.Insert(E.Base->clone());
        llvm::Value *Offset =
            B.CreateSub(B.CreatePtrToInt(Raw, Base->getType()), Base);
        C = B.CreateTrunc(B.CreateLShr(Offset, E.Shift), Ty);
        if (!llvm::cast<llvm::CallInst>(Raw)->hasRetAttr(
                llvm::Attribute::NonNull)) {
          C = B.CreateSelect(B.CreateIsNull(Raw),
                             llvm::Constant::getNullValue(Ty), C);
        }
      }
      New->addIncoming(C, From);
    }
    return New;
  }

  // Points the null tests of `V` at `Key`, and the uses of `V` where it is
  // known not to be null at `Sum`.
  void rewriteUses(llvm::Value *V, llvm::Value *Key, llvm::Value *Sum) {
    llvm::SmallVector<llvm::BasicBlockEdge, 4> Edges = notNullEdges(V);
    llvm::SmallVector<llvm::Use *, 16> Behind;
    llvm::SmallVector<llvm::ICmpInst *, 4> Tests;
    for (llvm::Use &U : V->uses()) {
      auto *Cmp = llvm::dyn_cast<llvm::ICmpInst>(U.getUser());
      if (Cmp && nullTestOperand(Cmp) == V) {
        Tests.push_back(Cmp);
      } else if (behindAny(Edges, U)) {
        Behind.push_back(&U);
      }
    }
    for (llvm::Use *U : Behind)
      U->set(Sum);
    for (llvm::ICmpInst *Cmp : Tests) {
      llvm::IRBuilder<> B(Cmp);
      llvm::Value *New = isZero(B, Key, Cmp->getPredicate());
      if (auto *NI = llvm::dyn_cast<llvm::Instruction>(New))
        NI->takeName(Cmp);
      Cmp->replaceAllUsesWith(New);
      Cmp->eraseFromParent();
      Stats.Tests++;
    }
  }

  // Collects the PHI nodes that lead decoded references to the tested `Root`.
  // Splitting them is worth it only when nothing needs the joined references
  // any more, so a PHI node with other readers is taken as it is, like any
  // other pointer that comes in.
  bool collectWeb(llvm::PHINode *Root, llvm::SetVector<llvm::PHINode *> &Web) {
    llvm::SmallPtrSet<llvm::PHINode *, 8> Whole;
    for (;;) {
      Web.clear();
      Web.insert(Root);
      bool AnyDecode = false;
      for (unsigned N = 0; N < Web.size(); ++N) {
        llvm::PHINode *Phi = Web[N];
        for (unsigned K = 0, E = Phi->getNumIncomingValues(); K != E; ++K) {
          llvm::Value *In = Phi->getIncomingValue(K);
          auto *InPhi = llvm::dyn_cast<llvm::PHINode>(In);
          if (InPhi && !Whole.count(InPhi)) {
            Web.insert(InPhi);
            if (Web.size() > kMaxPhis)
              return false;
            continue;
          }
          if (decodeOf(In))
            AnyDecode = true;
          // The key is computed at the end of the incoming block.
          llvm::Instruction *Term = Phi->getIncomingBlock(K)->getTerminator();
          if (Term->isEHPad() || In == Term)
            return false;
        }
      }
      if (!AnyDecode)
        return false;
      llvm::PHINode *Kept = nullptr;
      for (llvm::PHINode *Phi : Web) {
        llvm::SmallVector<llvm::BasicBlockEdge, 4> Edges = notNullEdges(Phi);
        for (llvm::Use &U : Phi->uses()) {
          auto *User = llvm::cast<llvm::Instruction>(U.getUser());
          auto *UserPhi = llvm::dyn_cast<llvm::PHINode>(User);
          if (nullTestOperand(User) != Phi &&
              !(UserPhi && Web.count(UserPhi)) && !behindAny(Edges, U)) {
            Kept = Phi;
            break;
          }
        }
        if (Kept)
          break;
      }
      if (!Kept)
        return true;
      if (Kept == Root)
        return false;
      Whole.insert(Kept);
    }
  }

  // Splits the PHI nodes that lead decoded references to the tested `Root`.
  void foldPhi(llvm::PHINode *Root) {
    llvm::SetVector<llvm::PHINode *> Web;
    if (!collectWeb(Root, Web))
      return;

    llvm::Type *KeyTy = llvm::Type::getInt64Ty(F.getContext());
    llvm::DenseMap<llvm::PHINode *, std::pair<llvm::PHINode *, llvm::PHINode *>>
        Split; // -> key, sum
    for (llvm::PHINode *Phi : Web) {
      llvm::IRBuilder<> B(Phi);
      unsigned N = Phi->getNumIncomingValues();
      Split[Phi] = {B.CreatePHI(KeyTy, N, "ref.key"),
                    B.CreatePHI(Phi->getType(), N, "ref.sum")};
      Stats.Phis++;
    }
    // A block may be named by several incoming edges; they must agree.
    llvm::DenseMap<std::pair<llvm::BasicBlock *, llvm::Value *>, llvm::Value *>
        Keys;
    for (llvm::PHINode *Phi : Web) {
      auto [KeyPhi, SumPhi] = Split[Phi];
      for (unsigned K = 0, E = Phi->getNumIncomingValues(); K != E; ++K) {
        llvm::Value *In = Phi->getIncomingValue(K);
        llvm::BasicBlock *From = Phi->getIncomingBlock(K);
        llvm::Value *Key = nullptr, *Sum = In;
        auto *InPhi = llvm::dyn_cast<llvm::PHINode>(In);
        if (InPhi && Web.count(InPhi)) {
          Key = Split[InPhi].first;
          Sum = Split[InPhi].second;
        } else {
          llvm::Value *&Cached = Keys[{From, In}];
          Decode D = decodeOf(In);
          if (!Cached) {
            llvm::IRBuilder<> B(From->getTerminator());
            Cached = D ? B.CreateZExtOrTrunc(D.Key, KeyTy)
                       : B.CreatePtrToInt(
                             B.CreateAddrSpaceCast(
                                 In, llvm::PointerType::get(F.getContext(), 0)),
                             KeyTy);
          }
          Key = Cached;
          if (D) {
            Sum = D.Sum;
            Decodes[In].Folded = true;
          }
        }
        KeyPhi->addIncoming(Key, From);
        SumPhi->addIncoming(Sum, From);
      }
    }
    for (llvm::PHINode *Phi : Web) {
      rewriteUses(Phi, Split[Phi].first, Split[Phi].second);
    }
    // Only the PHI nodes of the web still name each other.
    for (llvm::PHINode *Phi : Web) {
      Phi->replaceAllUsesWith(llvm::PoisonValue::get(Phi->getType()));
    }
    for (llvm::PHINode *Phi : Web)
      Phi->eraseFromParent();
  }

  // What still reads the decoded reference is mostly the slow path of the
  // load barrier. Computes it there and not on the way past.
  void sinkColdDecodes(llvm::LoopInfo &LI) {
    for (auto &Entry : Decodes) {
      Decode &D = Entry.second;
      if (D && D.Folded && !D.Ref->use_empty())
        sink(D, LI);
    }
    // Deleting the reference takes the sum along if nothing else reads it, so
    // the sum is only looked up after that.
    for (auto &Entry : Decodes) {
      Decode &D = Entry.second;
      for (llvm::WeakTrackingVH *VH : {&D.Ref, &D.Sum}) {
        if (llvm::Value *V = *VH)
          llvm::RecursivelyDeleteTriviallyDeadInstructions(V);
      }
    }
  }

  void sink(Decode &D, llvm::LoopInfo &LI) {
    auto *Ref = llvm::cast<llvm::Instruction>(D.Ref);
    llvm::BasicBlock *Home = Ref->getParent();
    llvm::SetVector<llvm::BasicBlock *> Blocks;
    llvm::Use *OnEdge = nullptr;
    for (llvm::Use &U : Ref->uses()) {
      auto *User = llvm::cast<llvm::Instruction>(U.getUser());
      llvm::BasicBlock *At = User->getParent();
      if (auto *Phi = llvm::dyn_cast<llvm::PHINode>(User)) {
        At = Phi->getIncomingBlock(U);
        if (At == Home) {
          if (OnEdge)
            return;
          OnEdge = &U;
          continue;
        }
        if (At->getTerminator()->isEHPad())
          return;
      } else if (At == Home) {
        return;
      }
      if (!DT.isReachableFromEntry(At))
        return;
      // Never into a loop that the decode is not part of.
      llvm::Loop *L = LI.getLoopFor(At);
      if (L && !L->contains(Home))
        return;
      Blocks.insert(At);
    }
    if (OnEdge) {
      // The slow paths of two barriers may have been merged into one, with a
      // PHI node for the reference. Then the edge to it gets a block of its
      // own, and the other way out of this block is left without the select.
      auto *Term = llvm::dyn_cast<llvm::BranchInst>(Home->getTerminator());
      llvm::BasicBlock *To =
          llvm::cast<llvm::Instruction>(OnEdge->getUser())->getParent();
      if (!Blocks.empty() || !Term || Term->getNumSuccessors() != 2 ||
          Term->getSuccessor(0) == Term->getSuccessor(1) ||
          To->getSinglePredecessor()) {
        return;
      }
      Blocks.insert(llvm::SplitEdge(Home, To, &DT, &LI));
    }
    if (Blocks.size() > kMaxColdBlocks)
      return;
    for (llvm::BasicBlock *BB : Blocks) {
      llvm::Instruction *Where = BB->getTerminator();
      for (llvm::Instruction &I : *BB) {
        if (!llvm::isa<llvm::PHINode>(I) &&
            llvm::is_contained(I.operands(), Ref)) {
          Where = &I;
          break;
        }
      }
      llvm::IRBuilder<> B(Where);
      llvm::Value *Copy =
          B.CreateSelect(isZero(B, D.Key, llvm::ICmpInst::ICMP_EQ),
                         llvm::Constant::getNullValue(Ref->getType()), D.Sum);
      Ref->replaceUsesWithIf(Copy, [&](llvm::Use &U) {
        auto *User = llvm::cast<llvm::Instruction>(U.getUser());
        auto *Phi = llvm::dyn_cast<llvm::PHINode>(User);
        return (Phi ? Phi->getIncomingBlock(U) : User->getParent()) == BB;
      });
    }
    Stats.Sunk++;
  }

  // The heap base never changes, and in a register it makes the sum a single
  // address computation. Holding it there costs more than it saves once the
  // loop calls something on every iteration, so only innermost loops whose
  // calls are all on side paths (the slow paths of barriers and polls) get it.
  void hoistBases(llvm::LoopInfo &LI) {
    for (llvm::Loop *L : LI.getLoopsInPreorder()) {
      llvm::BasicBlock *Latch = L->getLoopLatch();
      if (!L->isInnermost() || !Latch)
        continue;
      llvm::MapVector<llvm::Value *, llvm::SmallVector<llvm::LoadInst *, 4>>
          Bases;
      bool Calls = false;
      for (llvm::BasicBlock *BB : L->blocks()) {
        for (llvm::Instruction &I : *BB) {
          if (auto *Load = llvm::dyn_cast<llvm::LoadInst>(&I)) {
            if (isBaseLoad(Load)) {
              Bases[Load->getPointerOperand()].push_back(Load);
            }
          } else if (llvm::isa<llvm::CallBase>(I) &&
                     !I.isLifetimeStartOrEnd() && I.mayReadOrWriteMemory() &&
                     DT.dominates(BB, Latch)) {
            Calls = true;
          }
        }
      }
      // The slow paths of barriers read the bounds of the heap as well. Those
      // stay where they are if there is no room for all.
      if (Bases.size() > kMaxBases) {
        Bases.remove_if([&](const auto &Entry) {
          return llvm::none_of(Entry.second, [&](llvm::LoadInst *Load) {
            return DT.dominates(Load->getParent(), Latch);
          });
        });
      }
      if (Calls || Bases.empty() || Bases.size() > kMaxBases)
        continue;
      llvm::BasicBlock *Before = L->getLoopPreheader();
      if (!Before) {
        Before = llvm::InsertPreheaderForLoop(L, &DT, &LI, nullptr, false);
      }
      if (!Before)
        continue;
      for (auto &Entry : Bases) {
        llvm::LoadInst *First = Entry.second.front();
        First->moveBefore(before(Before->getTerminator()));
        for (llvm::LoadInst *Load : llvm::drop_begin(Entry.second)) {
          Load->replaceAllUsesWith(First);
          Load->eraseFromParent();
        }
        Stats.Bases++;
      }
    }
  }

  // Reads one of the bounds and bases of the heap from the runtime's state
  // record. They are the 64-bit words behind the flag bytes at its start, and
  // are set once, before any managed code runs. (The load says so with
  // !invariant.load, but merging it with another load may have dropped that.)
  static bool isBaseLoad(const llvm::Value *V) {
    auto *Load = llvm::dyn_cast<llvm::LoadInst>(V);
    if (!Load || !Load->isSimple() || !Load->getType()->isIntegerTy(64)) {
      return false;
    }
    const llvm::Value *Ptr = Load->getPointerOperand();
    const llvm::DataLayout &DL = Load->getModule()->getDataLayout();
    llvm::APInt Offset(DL.getIndexTypeSizeInBits(Ptr->getType()), 0);
    auto *Global = llvm::dyn_cast<llvm::GlobalVariable>(
        Ptr->stripAndAccumulateConstantOffsets(DL, Offset,
                                               /*AllowNonInbounds=*/true));
    return Global && Global->getName() == "scalanative_GC_helix_state" &&
           llvm::isa<llvm::Constant>(Ptr) && Offset.uge(8) && Offset.ult(40);
  }
};

} // namespace helix

#endif // SCALANATIVE_HELIX_DECODE_FOLD_H

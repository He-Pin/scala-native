// SPDX-License-Identifier: Apache-2.0
//
// Copyright 2026 Scala Native Contributors
//
// Precise stack roots for targets whose code generator has no statepoints.
//
// Only the 64-bit code generators of LLVM lower `gc.statepoint` in full: 32-bit
// x86 and ARM stop at the first one. Everything that makes the roots precise
// has been done by the time the statepoints stand in the function though: each
// one lists the values that are live at its call, and the relocations say who
// reads them later. This takes the finished statepoints apart again:
//
//   - a value that is live at a call is kept in a slot of the frame, and read
//     back from there where the relocated value is needed;
//   - the call becomes a plain call;
//   - the slots are marked with `llvm.gcroot`, which every code generator
//     knows, and the printer at the end of this file writes the same table for
//     them that HelixStackMapPrinter.h writes for statepoints.
//
// Nothing has to be linked, zeroed or taken down at run time, a function costs
// its stores and loads alone:
//
//   - A slot belongs to all the values that take over from each other, as the
//     operands of a PHI node and the relocations of a value do. The collector
//     updates it in place, so it still holds the value at the next call, and
//     nothing is stored again. A data flow analysis decides what a slot holds;
//     whatever chooses slots and places can only cost speed.
//   - The value is stored right before a call that finds it in the slot no
//     more, so a path that leaves out the call, as past a poll or an inlined
//     allocation, does not pay. It is stored earlier if that runs less often,
//     as before a loop with a call inside.
//   - Values that are never live at the same call share a slot.
//
// `llvm.gcroot` knows roots by function and not by call, and has them cleared
// on entry for that reason. Here a call tells itself which slots it uses: its
// debug location is a unique node, which LLVM hands to the printer with the
// call. A slot can hold anything at a call that does not name it.

#ifndef SCALANATIVE_HELIX_SLOT_ROOTS_H
#define SCALANATIVE_HELIX_SLOT_ROOTS_H

#include "HelixLlvmCompat.h"
#include "HelixPins.h"
#include "HelixStackMapPrinter.h"

#include "llvm/ADT/BitVector.h"
#include "llvm/ADT/DenseMap.h"
#include "llvm/ADT/MapVector.h"
#include "llvm/ADT/PostOrderIterator.h"
#include "llvm/ADT/STLExtras.h"
#include "llvm/ADT/SetVector.h"
#include "llvm/ADT/SmallPtrSet.h"
#include "llvm/ADT/SmallVector.h"
#include "llvm/Analysis/BlockFrequencyInfo.h"
#include "llvm/Analysis/BranchProbabilityInfo.h"
#include "llvm/Analysis/LoopInfo.h"
#include "llvm/Analysis/TargetTransformInfo.h"
#include "llvm/CodeGen/TargetSubtargetInfo.h"
#include "llvm/IR/CFG.h"
#include "llvm/IR/Constants.h"
#include "llvm/IR/DIBuilder.h"
#include "llvm/IR/DebugInfoMetadata.h"
#include "llvm/IR/Dominators.h"
#include "llvm/IR/IRBuilder.h"
#include "llvm/IR/InstIterator.h"
#include "llvm/IR/Instructions.h"
#include "llvm/IR/IntrinsicInst.h"
#include "llvm/IR/Statepoint.h"
#include "llvm/Support/CommandLine.h"
#include "llvm/Transforms/Utils/BasicBlockUtils.h"
#include "llvm/Transforms/Utils/Local.h"

#include <algorithm>
#include <cstdlib>
#include <mutex>
#include <vector>

namespace helix {

constexpr const char *kSlotStrategy = "helix-slots";

// What a call keeps in the slots of its frame.
struct SlotCall {
  struct Ref {
    unsigned Slot;
    int Base; // the index in Refs of what it is derived from, or -1
    bool Derived;
  };
  struct Raw {
    unsigned Slot;
    uint64_t Offset, Count; // in bytes, and in words
  };
  llvm::SmallVector<Ref, 4> Refs;
  llvm::SmallVector<Raw, 0> Raws;
  bool Unlisted = false;
  bool OddFrame = false; // see hasOddFrame
  const llvm::Function *In = nullptr;
  const llvm::Module *Of = nullptr;
};

// The calls of the functions that are not printed yet. Code generation runs in
// the process of the plugin; a call that is not found here has no entry in the
// table, and its frame is scanned conservatively.
struct SlotCalls {
  std::mutex Lock;
  llvm::DenseMap<const llvm::DILocation *, SlotCall> Calls;
};
inline SlotCalls gSlotCalls;

struct SlotStats {
  unsigned Functions = 0, Calls = 0, Slots = 0, Stores = 0, EarlyStores = 0,
           Loads = 0, Kept = 0;
};

inline bool needsSlotRoots(const llvm::Module &M) {
  if (std::getenv("HELIX_SP_SLOT_ROOTS")) return true; // to test on others
  return M.getDataLayout().getPointerSize() < 8;
}

// The scope of locations in functions without debug information. It belongs to
// a compile unit for which LLVM writes none either.
class NoDebugScope {
  llvm::Module &M;
  llvm::DISubprogram *Scope = nullptr;

public:
  explicit NoDebugScope(llvm::Module &M) : M(M) {}

  llvm::DISubprogram *get() {
    if (Scope) return Scope;
    llvm::DIBuilder DIB(M);
    llvm::DIFile *File = DIB.createFile("helix", "");
    DIB.createCompileUnit(llvm::dwarf::DW_LANG_C, File, "", false, "", 0, "",
                          llvm::DICompileUnit::NoDebug);
    Scope = DIB.createFunction(
        File, "helix", "", File, 0,
        DIB.createSubroutineType(DIB.getOrCreateTypeArray({})), 0,
        llvm::DINode::FlagZero, llvm::DISubprogram::SPFlagDefinition);
    DIB.finalize();
    return Scope;
  }
};

class SlotRoots {
  using Value = llvm::Value;
  using BasicBlock = llvm::BasicBlock;
  using Instruction = llvm::Instruction;

  // A statepoint and the values its call keeps.
  struct Point {
    llvm::GCStatepointInst *SP;
    struct Live {
      Value *V;
      int Base = -1;        // the index in Lives of what it is derived from
      bool IsBase = false;  // is its own, whatever Base says
      bool Pin = false;
      llvm::GCRelocateInst *Normal = nullptr, *Unwind = nullptr;
      unsigned Slot = 0;
      bool Store = false;
    };
    llvm::SmallVector<Live, 8> Lives;
    double Freq = 0;
  };

  // What happens to slots in a block, in order.
  struct Event {
    enum Kind { Call, Define, Store } K;
    unsigned Index; // of the point, or the slot
    Value *V;
  };

  struct EarlyStore {
    Instruction *Before;
    Value *V;
    unsigned Slot;
  };

  using State = std::vector<Value *>;

  llvm::Function &F;
  SlotStats &Stats;
  NoDebugScope &NoScope;
  std::vector<Point> Points;
  llvm::DenseMap<const Instruction *, unsigned> PointOf;

  // Values that share a slot: a forest, with the calls at which any value of
  // the tree is live at its root.
  llvm::DenseMap<Value *, unsigned> IdOf;
  std::vector<Value *> Values;
  std::vector<unsigned> Parent;
  std::vector<llvm::BitVector> LiveAt;
  std::vector<unsigned> SlotOf; // of a root
  unsigned NumSlots = 0;

  std::vector<BasicBlock *> Order;
  llvm::DenseMap<const BasicBlock *, unsigned> BlockIndex;
  std::vector<std::vector<Event>> Events;
  std::vector<State> In, Out; // of the blocks in Order
  llvm::SmallVector<EarlyStore, 8> Early;

  static Value *unvisited() { return denseMapEmptyPointer<Value>(); }

  static bool isRef(const Value *V) {
    auto *PT = llvm::dyn_cast<llvm::PointerType>(V->getType());
    return PT && PT->getAddressSpace() == 1;
  }

  unsigned idOf(Value *V) {
    auto [It, New] =
        IdOf.try_emplace(V, static_cast<unsigned>(Values.size()));
    if (New) {
      Values.push_back(V);
      Parent.push_back(It->second);
      LiveAt.emplace_back(static_cast<unsigned>(Points.size()));
    }
    return It->second;
  }

  unsigned rootOf(unsigned Id) {
    while (Parent[Id] != Id) Id = Parent[Id] = Parent[Parent[Id]];
    return Id;
  }

  // Gives two values the same slot, unless a call needs both of them.
  void join(Value *A, Value *B) {
    if (llvm::isa<llvm::Constant>(A) || llvm::isa<llvm::Constant>(B)) return;
    const auto IA = IdOf.find(A), IB = IdOf.find(B);
    if (IA == IdOf.end() || IB == IdOf.end()) return;
    unsigned X = rootOf(IA->second), Y = rootOf(IB->second);
    if (X == Y || LiveAt[X].anyCommon(LiveAt[Y])) return;
    LiveAt[X] |= LiveAt[Y];
    LiveAt[Y] = llvm::BitVector();
    Parent[Y] = X;
  }

  bool slotOf(Value *V, unsigned &Slot) {
    auto It = IdOf.find(V);
    if (It == IdOf.end()) return false;
    Slot = SlotOf[rootOf(It->second)];
    return Slot != ~0u;
  }

  // The most that an argument takes on the stack. Each number inside a struct
  // or an array gets words of its own.
  static uint64_t sizeOnStack(llvm::Type *T, const llvm::DataLayout &DL) {
    uint64_t Count = 1;
    while (true) {
      if (auto *Array = llvm::dyn_cast<llvm::ArrayType>(T)) {
        Count *= Array->getNumElements();
        T = Array->getElementType();
      } else if (auto *Vector = llvm::dyn_cast<llvm::FixedVectorType>(T)) {
        Count *= Vector->getNumElements();
        T = Vector->getElementType();
      } else {
        break;
      }
    }
    uint64_t Bytes = 0;
    if (auto *Struct = llvm::dyn_cast<llvm::StructType>(T)) {
      for (llvm::Type *E : Struct->elements()) Bytes += sizeOnStack(E, DL);
    } else if (T->isSized()) {
      // and may have to start at an even word
      Bytes = llvm::alignTo(DL.getTypeAllocSize(T).getKnownMinValue(), 4) + 4;
    }
    return Count * Bytes;
  }

  // Whether the size of the frame that LLVM knows doesn't tell where the slots
  // or the return address are at a call.
  bool hasOddFrame() const {
    const llvm::Triple Target(F.getParent()->getTargetTriple());
    if (Target.isRISCV()) return F.isVarArg(); // see savesElsewhere for more
    if (!Target.isARM() && !Target.isThumb()) return false;
    if (F.isVarArg()) return true;
    for (const llvm::Argument &A : F.args()) {
      if (A.hasByValAttr()) return true; // partly behind the return address
    }
    if (F.doesNotReturn() && F.doesNotThrow() && !F.hasUWTable()) {
      return true; // saves no return address
    }
    // LLVM makes room for the arguments on the stack around every call, and
    // not once for all, where they take more than an instruction can skip,
    // which is least in the short instructions.
    const llvm::DataLayout &DL = F.getParent()->getDataLayout();
    for (const Instruction &I : llvm::instructions(F)) {
      auto *Call = llvm::dyn_cast<llvm::CallBase>(&I);
      if (!Call || llvm::isa<llvm::DbgInfoIntrinsic>(Call)) continue;
      uint64_t Bytes = 0;
      for (unsigned A = 0; A < Call->arg_size(); A++) {
        if (llvm::Type *T = Call->getParamByValType(A)) {
          Bytes += DL.getTypeAllocSize(T).getFixedValue() + 8;
        } else {
          Bytes += sizeOnStack(Call->getArgOperand(A)->getType(), DL);
        }
      }
      if (Bytes >= 500) return true;
    }
    return false;
  }

  void collect(llvm::BlockFrequencyInfo &BFI) {
    for (BasicBlock *BB : Order) {
      for (Instruction &I : *BB) {
        auto *SP = llvm::dyn_cast<llvm::GCStatepointInst>(&I);
        if (!SP) continue;
        PointOf[SP] = static_cast<unsigned>(Points.size());
        Points.push_back({SP, {}, relative(BFI, BB)});
      }
    }
    for (Point &P : Points) {
      llvm::DenseMap<Value *, int> Index;
      auto Add = [&](Value *V) {
        auto [It, New] = Index.try_emplace(V, static_cast<int>(P.Lives.size()));
        if (New) {
          typename Point::Live L;
          L.V = V;
          P.Lives.push_back(L);
        }
        return It->second;
      };
      llvm::SmallVector<llvm::GCRelocateInst *, 16> Relocs, Twins;
      for (const llvm::GCRelocateInst *R : P.SP->getGCRelocates()) {
        Relocs.push_back(const_cast<llvm::GCRelocateInst *>(R));
        // What is derived from a value comes behind it.
        Value *Base = R->getBasePtr();
        if (!llvm::isa<llvm::Constant>(Base)) Add(Base);
      }
      for (llvm::GCRelocateInst *R : Relocs) {
        Value *Derived = R->getDerivedPtr(), *Base = R->getBasePtr();
        if (llvm::isa<llvm::Constant>(Derived)) {
          R->replaceAllUsesWith(Derived);
          Twins.push_back(R);
          continue;
        }
        const int D = Add(Derived);
        if (Base == Derived) {
          P.Lives[D].IsBase = true;
        } else if (!llvm::isa<llvm::Constant>(Base)) {
          const int B = Add(Base);
          P.Lives[B].IsBase = true;
          P.Lives[D].Base = B;
        }
        if (isPinRelocation(R)) {
          P.Lives[D].Pin = true;
          Twins.push_back(R);
          continue;
        }
        auto *Pad = llvm::dyn_cast<llvm::LandingPadInst>(R->getArgOperand(0));
        llvm::GCRelocateInst *&Known =
            Pad ? P.Lives[D].Unwind : P.Lives[D].Normal;
        if (Known) {
          R->replaceAllUsesWith(Known);
          Twins.push_back(R);
          continue;
        }
        // Where it dominates its twins.
        Known = R;
        auto *II = llvm::dyn_cast<llvm::InvokeInst>(P.SP);
        R->moveBefore(helix::before(
            Pad  ? &*Pad->getParent()->getFirstInsertionPt()
            : II ? &*II->getNormalDest()->getFirstInsertionPt()
                 : P.SP->getNextNode()));
      }
      for (llvm::GCRelocateInst *R : Twins) R->eraseFromParent();
    }
    for (unsigned I = 0; I < Points.size(); I++) {
      for (typename Point::Live &L : Points[I].Lives) {
        LiveAt[idOf(L.V)].set(I);
      }
    }
  }

  static double relative(llvm::BlockFrequencyInfo &BFI, const BasicBlock *BB) {
    const uint64_t Entry =
        BFI.getBlockFreq(&BB->getParent()->getEntryBlock()).getFrequency();
    return static_cast<double>(BFI.getBlockFreq(BB).getFrequency()) /
           static_cast<double>(std::max<uint64_t>(Entry, 1));
  }

  // The values that only pass a reference on between two that are live at a
  // call: a PHI node is not live at any itself, but its operands and its users
  // can be.
  void addPhis() {
    for (BasicBlock *BB : Order) {
      for (llvm::PHINode &Phi : BB->phis()) {
        if (isRef(&Phi)) idOf(&Phi);
      }
    }
    for (Point &P : Points) {
      for (typename Point::Live &L : P.Lives) {
        if (L.Normal) idOf(L.Normal);
        if (L.Unwind) idOf(L.Unwind);
      }
    }
  }

  void chooseSlots() {
    // Hot calls first: what stays in the slot there is stored less often.
    std::vector<unsigned> ByHeat(Points.size());
    for (unsigned I = 0; I < ByHeat.size(); I++) ByHeat[I] = I;
    llvm::stable_sort(ByHeat, [&](unsigned A, unsigned B) {
      return Points[A].Freq > Points[B].Freq;
    });
    for (unsigned I : ByHeat) {
      for (typename Point::Live &L : Points[I].Lives) {
        if (L.Normal) join(L.V, L.Normal);
        if (L.Unwind) join(L.V, L.Unwind);
      }
    }
    for (BasicBlock *BB : Order) {
      for (llvm::PHINode &Phi : BB->phis()) {
        if (!isRef(&Phi)) continue;
        for (Value *V : Phi.incoming_values()) join(&Phi, V);
      }
    }
    std::vector<double> Weight(Values.size(), 0);
    for (Point &P : Points) {
      for (typename Point::Live &L : P.Lives) {
        Weight[rootOf(IdOf[L.V])] += P.Freq;
      }
    }
    std::vector<unsigned> Roots;
    for (unsigned I = 0; I < Values.size(); I++) {
      if (Parent[I] == I && LiveAt[I].any()) Roots.push_back(I);
    }
    llvm::stable_sort(
        Roots, [&](unsigned A, unsigned B) { return Weight[A] > Weight[B]; });
    SlotOf.assign(Values.size(), ~0u);
    std::vector<llvm::BitVector> Taken;
    for (unsigned R : Roots) {
      unsigned S = 0;
      while (S < Taken.size() && Taken[S].anyCommon(LiveAt[R])) S++;
      if (S == Taken.size()) {
        Taken.emplace_back(static_cast<unsigned>(Points.size()));
      }
      Taken[S] |= LiveAt[R];
      SlotOf[R] = S;
    }
    NumSlots = static_cast<unsigned>(Taken.size());
    for (Point &P : Points) {
      for (typename Point::Live &L : P.Lives) {
        L.Slot = SlotOf[rootOf(IdOf[L.V])];
      }
    }
  }

  // ---------------------------------------------------------------------------
  // What the slots hold

  void listEvents() {
    Events.assign(Order.size(), {});
    llvm::DenseMap<const Instruction *, llvm::SmallVector<unsigned, 2>> StoreAt;
    // Early stores put a value into the slot of the PHI node it goes to.
    llvm::DenseMap<const Value *, llvm::SmallVector<unsigned, 2>> Visits;
    for (unsigned I = 0; I < Early.size(); I++) {
      StoreAt[Early[I].Before].push_back(I);
      Visits[Early[I].V].push_back(Early[I].Slot);
    }
    for (unsigned B = 0; B < Order.size(); B++) {
      for (Instruction &I : *Order[B]) {
        if (auto It = StoreAt.find(&I); It != StoreAt.end()) {
          for (unsigned E : It->second) {
            Events[B].push_back({Event::Store, Early[E].Slot, Early[E].V});
          }
        }
        if (auto It = PointOf.find(&I); It != PointOf.end()) {
          Events[B].push_back({Event::Call, It->second, nullptr});
          continue;
        }
        // A relocation appears in the slot with the call, and a PHI node at the
        // start of the block.
        if (llvm::isa<llvm::PHINode>(I) || llvm::isa<llvm::GCRelocateInst>(I)) {
          continue;
        }
        unsigned Slot;
        if (slotOf(&I, Slot)) Events[B].push_back({Event::Define, Slot, &I});
        if (auto It = Visits.find(&I); It != Visits.end()) {
          for (unsigned Other : It->second) {
            Events[B].push_back({Event::Define, Other, &I});
          }
        }
      }
    }
  }

  static Value *afterCall(const typename Point::Live &L, bool Unwinds) {
    if (L.Pin) return L.V;
    return Unwinds ? L.Unwind : L.Normal;
  }

  void leaveCall(const Point &P, State &S, bool Unwinds) const {
    std::fill(S.begin(), S.end(), nullptr);
    for (const typename Point::Live &L : P.Lives) {
      S[L.Slot] = afterCall(L, Unwinds);
    }
  }

  // `Unwinds` picks the edge if the block ends with an invoke.
  void leaveBlock(unsigned B, State &S, bool Unwinds, bool Record = false) {
    for (const Event &E : Events[B]) {
      switch (E.K) {
      case Event::Store: S[E.Index] = E.V; break;
      case Event::Define:
        // The slot has the value of the last time round.
        if (S[E.Index] == E.V) S[E.Index] = nullptr;
        break;
      case Event::Call: {
        Point &P = Points[E.Index];
        if (Record) {
          for (typename Point::Live &L : P.Lives) {
            L.Store = S[L.Slot] != L.V;
          }
        }
        leaveCall(P, S, Unwinds && llvm::isa<llvm::InvokeInst>(P.SP));
        break;
      }
      }
    }
  }

  // The state at the start of a block.
  void enterBlock(unsigned B, State &S) {
    BasicBlock *BB = Order[B];
    std::fill(S.begin(), S.end(), unvisited());
    if (BB->isEntryBlock()) {
      std::fill(S.begin(), S.end(), nullptr);
      return;
    }
    llvm::SmallVector<BasicBlock *, 4> Preds;
    llvm::SmallVector<const State *, 4> From;
    std::vector<State> Unwound; // edges of an invoke differ
    for (BasicBlock *Pred : llvm::predecessors(BB)) {
      auto It = BlockIndex.find(Pred);
      if (It != BlockIndex.end() && !llvm::is_contained(Preds, Pred)) {
        Preds.push_back(Pred);
      }
    }
    Unwound.reserve(Preds.size());
    for (BasicBlock *Pred : Preds) {
      const unsigned P = BlockIndex[Pred];
      auto *II = llvm::dyn_cast<llvm::InvokeInst>(Pred->getTerminator());
      if (II && II->getUnwindDest() == BB && !Out[P].empty()) {
        Unwound.push_back(In[P]);
        leaveBlock(P, Unwound.back(), true);
        From.push_back(&Unwound.back());
      } else {
        From.push_back(&Out[P]);
      }
    }
    llvm::SmallVector<std::pair<llvm::PHINode *, unsigned>, 8> Phis;
    for (llvm::PHINode &Phi : BB->phis()) {
      unsigned Slot;
      if (isRef(&Phi) && slotOf(&Phi, Slot)) Phis.push_back({&Phi, Slot});
    }
    for (unsigned I = 0; I < NumSlots; I++) {
      Value *Same = unvisited();
      bool Differs = false, Nothing = false;
      for (const State *X : From) {
        Value *V = X->empty() ? unvisited() : (*X)[I];
        if (V == unvisited()) continue;
        if (!V) {
          Nothing = true;
          break;
        }
        if (Same == unvisited()) Same = V;
        Differs |= Same != V;
      }
      if (Nothing) {
        S[I] = nullptr;
        continue;
      }
      if (Same == unvisited()) continue; // not reached yet
      Value *Found = nullptr;
      for (auto [Phi, Slot] : Phis) {
        if (Slot != I) continue;
        bool Matches = true;
        for (unsigned P = 0; P < Preds.size() && Matches; P++) {
          Value *V = From[P]->empty() ? unvisited() : (*From[P])[I];
          Matches = V == unvisited() ||
                    V == Phi->getIncomingValueForBlock(Preds[P]);
        }
        if (Matches) {
          Found = Phi;
          break;
        }
      }
      if (!Found && !Differs) {
        auto *Phi = llvm::dyn_cast<llvm::PHINode>(Same);
        if (!Phi || Phi->getParent() != BB) Found = Same;
      }
      S[I] = Found;
    }
  }

  // Runs until nothing changes. It starts out assuming the best of blocks that
  // have not been reached, and any solution is a sound one: what a slot holds
  // at the start of a block is what it holds at the end of every predecessor.
  void solve() {
    listEvents();
    In.assign(Order.size(), {});
    Out.assign(Order.size(), {});
    if (NumSlots == 0) return;
    std::vector<std::vector<uint8_t>> Changes(
        Order.size(), std::vector<uint8_t>(NumSlots, 0));
    State S(NumSlots);
    for (bool Again = true; Again;) {
      Again = false;
      for (unsigned B = 0; B < Order.size(); B++) {
        enterBlock(B, S);
        if (In[B].empty()) {
          In[B] = S;
        } else {
          bool Same = true;
          for (unsigned I = 0; I < NumSlots; I++) {
            // Two PHI nodes could take turns for ever.
            if (Changes[B][I] > 4) S[I] = nullptr;
            if (S[I] == In[B][I]) continue;
            Changes[B][I]++;
            Same = false;
          }
          if (Same) continue;
          In[B] = S;
        }
        Out[B] = S;
        leaveBlock(B, Out[B], false);
        Again = true;
      }
    }
    for (unsigned B = 0; B < Order.size(); B++) {
      S = In[B];
      leaveBlock(B, S, false, /*Record=*/true);
    }
  }

  // ---------------------------------------------------------------------------
  // Where to store

  // What it costs to have a value in its slot wherever it is defined.
  struct Plan {
    double Cost;
    bool AtDefinition; // as opposed to: in the operands of the PHI node
  };

  Instruction *afterDefinition(Value *V) {
    if (auto *I = llvm::dyn_cast<Instruction>(V)) {
      if (llvm::isa<llvm::PHINode>(I) || I->isTerminator()) {
        if (auto *II = llvm::dyn_cast<llvm::InvokeInst>(I)) {
          BasicBlock *To = II->getNormalDest();
          return To->getSinglePredecessor() ? &*To->getFirstInsertionPt()
                                            : nullptr;
        }
        return &*I->getParent()->getFirstInsertionPt();
      }
      return I->getNextNode();
    }
    return &*F.getEntryBlock().getFirstNonPHIOrDbgOrAlloca();
  }

  Plan planFor(Value *V, unsigned Slot, llvm::BlockFrequencyInfo &BFI,
               llvm::DenseMap<Value *, Plan> &Plans, unsigned Depth) {
    unsigned Own;
    if (!slotOf(V, Own) || Own != Slot) return {1e30, true};
    if (auto It = Plans.find(V); It != Plans.end()) return It->second;
    if (llvm::isa<llvm::GCRelocateInst>(V)) return Plans[V] = {0, false};
    Instruction *At = afterDefinition(V);
    Plan Result = {At && BlockIndex.count(At->getParent())
                       ? relative(BFI, At->getParent())
                       : 1e30,
                   true};
    auto *Phi = llvm::dyn_cast<llvm::PHINode>(V);
    if (!Phi || Depth > 16) return Plans[V] = Result;
    Plans[V] = {0, false}; // round a loop it costs nothing more
    double Sum = 0;
    for (unsigned I = 0; I < Phi->getNumIncomingValues(); I++) {
      if (!BlockIndex.count(Phi->getIncomingBlock(I))) continue;
      const double Edge = relative(BFI, Phi->getIncomingBlock(I));
      Sum += std::min(
          Edge,
          planFor(Phi->getIncomingValue(I), Slot, BFI, Plans, Depth + 1).Cost);
    }
    if (Sum < Result.Cost) Result = {Sum, false};
    return Plans[V] = Result;
  }

  void storeAt(Instruction *Before, Value *V, unsigned Slot) {
    for (const EarlyStore &E : Early) {
      if (E.Before == Before && E.V == V && E.Slot == Slot) return;
    }
    Early.push_back({Before, V, Slot});
  }

  void follow(Value *V, unsigned Slot, llvm::BlockFrequencyInfo &BFI,
              llvm::DenseMap<Value *, Plan> &Plans,
              llvm::SmallPtrSetImpl<Value *> &Done) {
    if (!Done.insert(V).second || llvm::isa<llvm::GCRelocateInst>(V)) return;
    auto *Phi = llvm::dyn_cast<llvm::PHINode>(V);
    if (Plans[V].AtDefinition || !Phi) {
      if (Instruction *At = afterDefinition(V)) storeAt(At, V, Slot);
      return;
    }
    for (unsigned I = 0; I < Phi->getNumIncomingValues(); I++) {
      BasicBlock *From = Phi->getIncomingBlock(I);
      if (!BlockIndex.count(From)) continue;
      Value *X = Phi->getIncomingValue(I);
      auto It = Plans.find(X);
      unsigned Own;
      const bool Mine = It != Plans.end() && slotOf(X, Own) && Own == Slot;
      if (Mine && It->second.Cost < relative(BFI, From)) {
        follow(X, Slot, BFI, Plans, Done);
      } else {
        storeAt(From->getTerminator(), X, Slot);
      }
    }
  }

  // Moves stores to where they run less often than the calls that need them.
  // An invoke defines its value on an edge, and a store for a PHI node of its
  // landing pad has no place, hence the tests for terminators.
  void placeEarly(llvm::BlockFrequencyInfo &BFI) {
    llvm::DenseMap<Value *, Plan> Plans;
    llvm::MapVector<Value *, std::pair<double, unsigned>> Needs;
    for (Point &P : Points) {
      for (typename Point::Live &L : P.Lives) {
        if (!L.Store) continue;
        auto &N = Needs[L.V];
        N.first += P.Freq;
        N.second = L.Slot;
      }
    }
    llvm::SmallPtrSet<Value *, 16> Done;
    for (auto &[V, N] : Needs) {
      const Plan Best = planFor(V, N.second, BFI, Plans, 0);
      if (Best.Cost < 0.9 * N.first) follow(V, N.second, BFI, Plans, Done);
    }
    llvm::erase_if(Early, [](const EarlyStore &E) {
      auto *II = llvm::dyn_cast<llvm::InvokeInst>(E.Before);
      return II && II == E.V;
    });
  }

  // ---------------------------------------------------------------------------
  // The new code

  // The place for the load of a relocated value: right before it is first
  // read, and in another block if every reader is behind that one. The slot
  // has to hold it there still.
  Instruction *placeOfLoad(llvm::GCRelocateInst *R, unsigned Slot,
                           const Value *SlotAlloca, llvm::DominatorTree &DT) {
    BasicBlock *Common = nullptr;
    for (llvm::Use &U : R->uses()) {
      auto *User = llvm::cast<Instruction>(U.getUser());
      BasicBlock *At = User->getParent();
      if (auto *Phi = llvm::dyn_cast<llvm::PHINode>(User)) {
        At = Phi->getIncomingBlock(U);
      }
      if (!BlockIndex.count(At)) return R;
      Common = Common ? DT.findNearestCommonDominator(Common, At) : At;
    }
    if (!Common) return R;
    BasicBlock *Home = R->getParent();
    if (Common != Home) {
      // Not into a loop.
      auto It = BlockIndex.find(Common);
      if (It == BlockIndex.end() || Common->isEHPad() ||
          In[It->second][Slot] != R || !SameLoop(Home, Common)) {
        Common = Home;
      }
    }
    Instruction *First = Common->getTerminator();
    for (llvm::User *U : R->users()) {
      auto *User = llvm::cast<Instruction>(U);
      if (User->getParent() == Common && !llvm::isa<llvm::PHINode>(User) &&
          User->comesBefore(First)) {
        First = User;
      }
    }
    // The slot can be used for something else before that.
    auto It = Common == Home ? R->getIterator() : Common->begin();
    for (; &*It != First; ++It) {
      auto *Store = llvm::dyn_cast<llvm::StoreInst>(&*It);
      if (PointOf.count(&*It) ||
          (Store && Store->getPointerOperand() == SlotAlloca)) {
        return &*It;
      }
    }
    return First;
  }

  llvm::function_ref<bool(BasicBlock *, BasicBlock *)> SameLoop;

  llvm::CallBase *plainCall(llvm::GCStatepointInst *SP) {
    llvm::SmallVector<Value *, 8> Args(SP->actual_arg_begin(),
                                       SP->actual_arg_end());
    auto *Type = llvm::cast<llvm::FunctionType>(SP->getParamElementType(
        llvm::GCStatepointInst::CalledFunctionPos));
    Value *Callee = SP->getActualCalledOperand();
    llvm::IRBuilder<> B(SP);
    llvm::CallBase *Call;
    if (auto *II = llvm::dyn_cast<llvm::InvokeInst>(SP)) {
      Call = B.CreateInvoke(Type, Callee, II->getNormalDest(),
                            II->getUnwindDest(), Args);
    } else {
      Call = B.CreateCall(Type, Callee, Args);
    }
    Call->setCallingConv(SP->getCallingConv());
    const llvm::AttributeList Attrs = SP->getAttributes();
    for (unsigned I = 0; I < Args.size(); I++) {
      for (llvm::Attribute A :
           Attrs.getParamAttrs(llvm::GCStatepointInst::CallArgsBeginPos + I)) {
        Call->addParamAttr(I, A);
      }
    }
    // Two calls that were merged would have one entry.
    Call->addFnAttr(llvm::Attribute::NoMerge);
    return Call;
  }

  // A location like that of the call, but one that no other call has.
  llvm::DILocation *uniqueLocation(const Instruction *I) {
    llvm::LLVMContext &Ctx = F.getContext();
    if (const llvm::DebugLoc &Old = I->getDebugLoc()) {
      return llvm::DILocation::getDistinct(Ctx, Old->getLine(),
                                           Old->getColumn(), Old->getScope(),
                                           Old->getInlinedAt());
    }
    llvm::DISubprogram *Own = F.getSubprogram();
    return llvm::DILocation::getDistinct(Ctx, 0, 0, Own ? Own : NoScope.get());
  }

  void rewrite(llvm::DominatorTree &DT) {
    llvm::LLVMContext &Ctx = F.getContext();
    auto *RefTy = llvm::PointerType::get(Ctx, 1);
    auto *PtrTy = llvm::PointerType::get(Ctx, 0);
    const llvm::DataLayout &DL = F.getParent()->getDataLayout();
    const llvm::Align WordAlign = DL.getABITypeAlign(RefTy);
    BasicBlock &Entry = F.getEntryBlock();

    llvm::SmallVector<llvm::AllocaInst *, 8> Slots;
    {
      llvm::IRBuilder<> B(&*Entry.begin());
      for (unsigned I = 0; I < NumSlots; I++) {
        auto *A = B.CreateAlloca(RefTy, nullptr, "helix.root");
        A->setAlignment(WordAlign);
        Slots.push_back(A);
      }
    }
    Stats.Slots += NumSlots;

    // The values that calls keep are known by now. Only real readers are left.
    for (Point &P : Points) {
      auto Live = P.SP->getOperandBundle(llvm::LLVMContext::OB_gc_live);
      if (!Live) continue;
      for (const llvm::Use &U : Live->Inputs) {
        P.SP->setOperand(U.getOperandNo(),
                         llvm::PoisonValue::get(U->getType()));
      }
    }
    for (const EarlyStore &E : Early) {
      llvm::IRBuilder<> B(E.Before);
      B.CreateAlignedStore(E.V, Slots[E.Slot], WordAlign);
      Stats.EarlyStores++;
    }
    std::vector<SlotCall> Calls(Points.size());
    const bool Odd = hasOddFrame();
    for (SlotCall &C : Calls) {
      C.OddFrame = Odd;
      C.In = &F;
      C.Of = F.getParent();
    }
    for (unsigned I = 0; I < Points.size(); I++) {
      Point &P = Points[I];
      llvm::SmallVector<const typename Point::Live *, 8> ToStore;
      for (typename Point::Live &L : P.Lives) {
        Calls[I].Refs.push_back(
            {L.Slot, L.IsBase ? -1 : L.Base, /*Derived=*/!L.IsBase});
        if (L.Store) {
          ToStore.push_back(&L);
        } else {
          Stats.Kept++;
        }
      }
      // In the order of the slots, which lets ARM store them together.
      llvm::sort(ToStore, [](auto *A, auto *B) { return A->Slot < B->Slot; });
      llvm::IRBuilder<> B(P.SP);
      for (auto *L : ToStore) {
        B.CreateAlignedStore(L->V, Slots[L->Slot], WordAlign);
        Stats.Stores++;
      }
    }
    dropDeadPhis();

    llvm::SmallVector<llvm::GCRelocateInst *, 16> Relocs;
    llvm::SmallVector<std::pair<Instruction *, unsigned>, 16> Loads;
    for (Point &P : Points) {
      for (typename Point::Live &L : P.Lives) {
        for (llvm::GCRelocateInst *R : {L.Normal, L.Unwind}) {
          if (!R) continue;
          Relocs.push_back(R);
          if (R->use_empty()) continue;
          llvm::IRBuilder<> B(placeOfLoad(R, L.Slot, Slots[L.Slot], DT));
          B.SetCurrentDebugLocation(llvm::DebugLoc());
          auto *Load = B.CreateAlignedLoad(RefTy, Slots[L.Slot], WordAlign);
          Load->takeName(R);
          R->replaceAllUsesWith(Load);
          Stats.Loads++;
        }
      }
    }

    // The raw slots of a frame, see HelixStackSlots.h.
    llvm::MapVector<llvm::AllocaInst *, unsigned> RawSlots;
    for (unsigned I = 0; I < Points.size(); I++) {
      auto Deopt = Points[I].SP->getOperandBundle(llvm::LLVMContext::OB_deopt);
      if (!Deopt) continue;
      for (size_t W = 0; W < Deopt->Inputs.size(); W += 3) {
        llvm::AllocaInst *A = nullptr;
        llvm::ConstantInt *Offset = nullptr, *Count = nullptr;
        if (W + 2 < Deopt->Inputs.size()) {
          A = llvm::dyn_cast<llvm::AllocaInst>(
              Deopt->Inputs[W].get()->stripPointerCasts());
          Offset = llvm::dyn_cast<llvm::ConstantInt>(Deopt->Inputs[W + 1]);
          Count = llvm::dyn_cast<llvm::ConstantInt>(Deopt->Inputs[W + 2]);
        }
        if (!A || !Offset || !Count || !A->isStaticAlloca()) {
          Calls[I].Unlisted = true;
          break;
        }
        const unsigned Slot =
            RawSlots
                .insert({A, NumSlots + static_cast<unsigned>(RawSlots.size())})
                .first->second;
        Calls[I].Raws.push_back(
            {Slot, Offset->getZExtValue(), Count->getZExtValue()});
      }
    }

    for (unsigned I = 0; I < Points.size(); I++) {
      llvm::GCStatepointInst *SP = Points[I].SP;
      llvm::CallBase *Call = plainCall(SP);
      llvm::DILocation *Where = uniqueLocation(SP);
      Call->setDebugLoc(llvm::DebugLoc(Where));
      {
        std::lock_guard<std::mutex> Guard(gSlotCalls.Lock);
        gSlotCalls.Calls[Where] = std::move(Calls[I]);
      }
      for (llvm::User *U : llvm::make_early_inc_range(SP->users())) {
        auto *Result = llvm::dyn_cast<llvm::GCResultInst>(U);
        if (!Result) continue;
        if (!Call->hasName()) Call->takeName(Result);
        Result->replaceAllUsesWith(Call);
        Result->eraseFromParent();
      }
      Stats.Calls++;
    }
    for (llvm::GCRelocateInst *R : Relocs) R->eraseFromParent();
    for (Point &P : Points) P.SP->eraseFromParent();

    // Marks the slots, and tells LLVM that they need no clearing: it leaves out
    // those that the entry block stores to. Such a store takes no instruction.
    llvm::SmallVector<Instruction *, 8> Allocas;
    for (auto &[A, Slot] : RawSlots) Allocas.push_back(A);
    dropLifetimes(Allocas);
    Instruction *Behind = &*Entry.begin();
    while (llvm::isa<llvm::AllocaInst>(Behind)) Behind = Behind->getNextNode();
    for (auto &[A, Slot] : RawSlots) {
      if (!A->comesBefore(Behind)) A->moveBefore(helix::before(Behind));
      Slots.push_back(A);
    }
    llvm::IRBuilder<> B(Behind);
    B.SetCurrentDebugLocation(llvm::DebugLoc());
    llvm::Function *Root =
        getIntrinsicDecl(F.getParent(), llvm::Intrinsic::gcroot);
    for (unsigned I = 0; I < Slots.size(); I++) {
      auto *Name = llvm::ConstantExpr::getIntToPtr(B.getInt32(I + 1), PtrTy);
      B.CreateCall(Root, {Slots[I], Name});
      B.CreateAlignedStore(llvm::UndefValue::get(RefTy), Slots[I],
                           llvm::Align(1));
    }
  }

  // Without them no two allocas share a slot. LLVM lists only one of those
  // that do, and the frame of the other would be scanned in full.
  void dropLifetimes(llvm::SmallVector<Instruction *, 8> Work) {
    llvm::SmallPtrSet<Instruction *, 16> Seen;
    llvm::SmallSetVector<Instruction *, 4> Markers;
    bool Unsure = false;
    while (!Work.empty()) {
      for (llvm::User *U : Work.pop_back_val()->users()) {
        auto *I = llvm::cast<Instruction>(U);
        if (I->isLifetimeStartOrEnd()) {
          Markers.insert(I);
        } else if (llvm::isa<llvm::SelectInst, llvm::PHINode>(I)) {
          Unsure = true;
        } else if (llvm::isa<llvm::CastInst, llvm::GetElementPtrInst>(I) &&
                   Seen.insert(I).second) {
          Work.push_back(I);
        }
      }
    }
    if (Unsure) {
      // A marker of a choice stands for several allocas. The others would miss
      // it, and be taken for unused where they are not.
      for (Instruction &I : llvm::instructions(F)) {
        if (I.isLifetimeStartOrEnd()) Markers.insert(&I);
      }
    }
    for (Instruction *I : Markers) I->eraseFromParent();
  }

  // Relocated values that were read by a later statepoint alone meet in PHI
  // nodes that nothing reads any more.
  void dropDeadPhis() {
    llvm::SmallPtrSet<llvm::PHINode *, 16> Used;
    llvm::SmallVector<llvm::PHINode *, 16> Work, All;
    for (BasicBlock *BB : Order) {
      for (llvm::PHINode &Phi : BB->phis()) {
        if (!isRef(&Phi)) continue;
        All.push_back(&Phi);
        for (llvm::User *U : Phi.users()) {
          auto *Next = llvm::dyn_cast<llvm::PHINode>(U);
          if (Next && isRef(Next)) continue;
          Used.insert(&Phi);
          Work.push_back(&Phi);
          break;
        }
      }
    }
    while (!Work.empty()) {
      for (Value *V : Work.pop_back_val()->incoming_values()) {
        auto *Phi = llvm::dyn_cast<llvm::PHINode>(V);
        if (Phi && Used.insert(Phi).second) Work.push_back(Phi);
      }
    }
    for (llvm::PHINode *Phi : All) {
      if (Used.count(Phi)) continue;
      Phi->replaceAllUsesWith(llvm::UndefValue::get(Phi->getType()));
      Phi->eraseFromParent();
    }
  }

public:
  SlotRoots(llvm::Function &F, SlotStats &Stats, NoDebugScope &NoScope)
      : F(F), Stats(Stats), NoScope(NoScope) {}

  bool run() {
    llvm::ReversePostOrderTraversal<llvm::Function *> RPO(&F);
    for (BasicBlock *BB : RPO) {
      BlockIndex[BB] = static_cast<unsigned>(Order.size());
      Order.push_back(BB);
    }
    if (Order.size() != F.size()) llvm::EliminateUnreachableBlocks(F);
    llvm::DominatorTree DT(F);
    llvm::LoopInfo LI(DT);
    llvm::BranchProbabilityInfo BPI(F, LI);
    llvm::BlockFrequencyInfo BFI(F, BPI, LI);
    auto Same = [&LI](BasicBlock *A, BasicBlock *B) {
      return LI.getLoopFor(A) == LI.getLoopFor(B);
    };
    SameLoop = Same;
    collect(BFI);
    if (Points.empty()) return false;
    addPhis();
    chooseSlots();
    solve();
    placeEarly(BFI);
    if (!Early.empty()) solve();
    rewrite(DT);
    Stats.Functions++;
    return true;
  }
};

// The conditional execution of ARM would fold calls of the two sides of a
// branch into one, whatever `nomerge` says, and lose an entry. Other shapes
// of branches keep every call.
inline void keepCallsApart(const llvm::Module &M) {
  const llvm::Triple Target(M.getTargetTriple());
  if (!Target.isARM() && !Target.isThumb()) return;
  auto &Options = llvm::cl::getRegisteredOptions();
  for (const char *Name :
       {"disable-ifcvt-diamond", "disable-ifcvt-forked-diamond"}) {
    auto It = Options.find(Name);
    if (It == Options.end()) continue;
    static_cast<llvm::cl::opt<bool> *>(It->second)->setValue(true);
  }
}

// Barriers are called on cold paths, for as long as objects are marked or
// moved. 32-bit x86 has just three registers that a call may change, so GC
// functions call the barriers there through functions of this module that
// change none but those of the result and of the arguments. LLVM writes the
// saves, which thus cover what the target of the module has. With AVX it
// clears the upper halves of the vectors after it has restored them, so
// barriers are called as usual there.
class RegisterKeepingBarriers {
  static constexpr const char *kKeeps = "no_caller_saved_registers";
  // What decides which registers a function can use.
  static constexpr const char *kTargetAttributes[] = {
      "target-cpu", "target-features", "tune-cpu"};

  llvm::Module &M;
  llvm::FunctionAnalysisManager &FAM;
  llvm::LLVMContext &Ctx = M.getContext();
  llvm::Type *Word = llvm::Type::getInt32Ty(Ctx);
  llvm::Type *Byte = llvm::Type::getInt8Ty(Ctx);

  static bool haveSameTarget(const llvm::Function &A, const llvm::Function &B) {
    return llvm::all_of(kTargetAttributes, [&](const char *Name) {
      return A.getFnAttribute(Name) == B.getFnAttribute(Name);
    });
  }

  bool hasAvx(llvm::Function &F) {
    auto *Wide = llvm::FixedVectorType::get(llvm::Type::getFloatTy(Ctx), 8);
    return FAM.getResult<llvm::TargetIRAnalysis>(F).isTypeLegal(Wide);
  }

  static void keepRegisters(llvm::CallInst *Call) {
    Call->addFnAttr(llvm::Attribute::get(Call->getContext(), kKeeps));
    for (unsigned I = 0, E = Call->arg_size(); I != E; ++I)
      Call->addParamAttr(I, llvm::Attribute::InReg);
  }

  llvm::Function *create(llvm::Function *Barrier, const char *Suffix,
                         const llvm::Function &Caller) {
    llvm::Function *F = llvm::Function::createWithDefaultAttr(
        Barrier->getFunctionType(), llvm::GlobalValue::InternalLinkage, 0,
        Barrier->getName() + Suffix, &M);
    F->addFnAttr(kKeeps);
    F->addFnAttr(llvm::Attribute::NoInline);
    F->addFnAttr(llvm::Attribute::NoUnwind);
    if (Caller.hasUWTable()) F->setUWTableKind(Caller.getUWTableKind());
    for (const char *Name : kTargetAttributes) {
      if (Caller.hasFnAttribute(Name))
        F->addFnAttr(Caller.getFnAttribute(Name));
    }
    for (unsigned I = 0, E = F->arg_size(); I != E; ++I)
      F->addParamAttr(I, llvm::Attribute::InReg);
    return F;
  }

  static llvm::CallInst *forward(llvm::IRBuilder<> &B, llvm::Function *From,
                                 llvm::Function *To) {
    llvm::SmallVector<llvm::Value *, 2> Args;
    for (llvm::Argument &A : From->args()) Args.push_back(&A);
    llvm::CallInst *Call = B.CreateCall(To, Args);
    Call->setCallingConv(To->getCallingConv());
    if (Call->getType()->isVoidTy()) {
      B.CreateRetVoid();
    } else {
      B.CreateRet(Call);
    }
    return Call;
  }

  // Saves all registers that the barrier may change.
  llvm::Function *createSaving(llvm::Function *Barrier, const char *Suffix,
                               const llvm::Function &Caller) {
    llvm::Function *F = create(Barrier, Suffix, Caller);
    llvm::IRBuilder<> B(llvm::BasicBlock::Create(Ctx, "", F));
    forward(B, F, Barrier);
    return F;
  }

  // The fields of HelixBarrierState, see HelixHeap.h.
  enum StateField {
    kRegionShift = 3,
    kHeapBase = 4,
    kHeapSize = 8,
    kCSet = 20
  };

  llvm::Value *field(llvm::IRBuilder<> &B, llvm::Type *Ty, StateField Offset) {
    constexpr const char *Name = "scalanative_GC_helix_state";
    llvm::GlobalValue *State = M.getNamedValue(Name);
    if (!State) {
      State = new llvm::GlobalVariable(
          M, Byte, false, llvm::GlobalValue::ExternalLinkage, nullptr, Name);
      State->setVisibility(llvm::GlobalValue::HiddenVisibility);
    }
    return B.CreateLoad(Ty, B.CreateConstInBoundsGEP1_32(Byte, State, Offset));
  }

  // Most references are to objects that stay. The barrier says so with a few
  // loads, which need no vector register, so the others are saved later.
  llvm::Function *createLoadBarrier(llvm::Function *Barrier,
                                    const llvm::Function &Caller) {
    llvm::Function *Moving = createSaving(Barrier, "_moving", Caller);
    Moving->addFnAttr(llvm::Attribute::Cold);
    llvm::Function *F = create(Barrier, "_keep", Caller);
    auto *Entry = llvm::BasicBlock::Create(Ctx, "", F);
    auto *InHeap = llvm::BasicBlock::Create(Ctx, "", F);
    auto *Stays = llvm::BasicBlock::Create(Ctx, "", F);
    auto *Moves = llvm::BasicBlock::Create(Ctx, "", F);
    llvm::IRBuilder<> B(Entry);
    llvm::Value *Ref = F->getArg(0);
    llvm::Value *Offset =
        B.CreateSub(B.CreatePtrToInt(Ref, Word), field(B, Word, kHeapBase));
    B.CreateCondBr(B.CreateICmpULT(Offset, field(B, Word, kHeapSize)), InHeap,
                   Stays);
    B.SetInsertPoint(InHeap);
    llvm::Value *Shift = B.CreateZExt(field(B, Byte, kRegionShift), Word);
    llvm::Value *Table = field(B, llvm::PointerType::get(Ctx, 0), kCSet);
    llvm::Value *Place = B.CreateGEP(Byte, Table, B.CreateLShr(Offset, Shift));
    llvm::LoadInst *State = B.CreateLoad(Byte, Place);
    State->setAtomic(llvm::AtomicOrdering::Monotonic);
    State->setAlignment(llvm::Align(1));
    B.CreateCondBr(B.CreateIsNull(State), Stays, Moves);
    B.SetInsertPoint(Stays);
    B.CreateRet(Ref);
    B.SetInsertPoint(Moves);
    keepRegisters(forward(B, F, Moving));
    return F;
  }

  template <typename Create> void redirect(const char *Name, Create create) {
    llvm::Function *Barrier = M.getFunction(Name);
    if (!Barrier || !Barrier->isDeclaration()) return;
    llvm::SmallVector<llvm::CallInst *, 64> Calls;
    for (llvm::User *U : Barrier->users()) {
      auto *Call = llvm::dyn_cast<llvm::CallInst>(U);
      if (Call && Call->getCalledFunction() == Barrier &&
          Call->getFunction()->hasGC()) {
        Calls.push_back(Call);
      }
    }
    if (Calls.empty()) return;
    llvm::Function &First = *Calls.front()->getFunction();
    if (hasAvx(First)) return;
    llvm::Function *Keep = create(Barrier, First);
    for (llvm::CallInst *Call : Calls) {
      if (!haveSameTarget(*Call->getFunction(), First)) continue;
      Call->setCalledFunction(Keep);
      keepRegisters(Call);
    }
  }

public:
  RegisterKeepingBarriers(llvm::Module &M, llvm::FunctionAnalysisManager &FAM)
      : M(M), FAM(FAM) {}

  void run() {
    const llvm::Triple Target(M.getTargetTriple());
    if (Target.getArch() != llvm::Triple::x86 || Target.isOSWindows()) return;
    redirect("scalanative_GC_helix_load_barrier",
             [&](llvm::Function *Barrier, const llvm::Function &Caller) {
               return createLoadBarrier(Barrier, Caller);
             });
    redirect("scalanative_GC_helix_satb_barrier",
             [&](llvm::Function *Barrier, const llvm::Function &Caller) {
               return createSaving(Barrier, "_keep", Caller);
             });
  }
};

// Runs last. Functions that never had a statepoint need no strategy.
inline bool lowerToSlotRoots(llvm::Module &M,
                             llvm::FunctionAnalysisManager &FAM,
                             SlotStats &Stats) {
  if (!needsSlotRoots(M)) return false;
  keepCallsApart(M);
  RegisterKeepingBarriers(M, FAM).run();
  NoDebugScope NoScope(M);
  for (llvm::Function &F : M) {
    if (F.isDeclaration() || !F.hasGC() || F.getGC() != "statepoint-example") {
      continue;
    }
    if (SlotRoots(F, Stats, NoScope).run()) {
      F.setGC(kSlotStrategy);
    } else {
      F.clearGC();
    }
  }
  return true;
}

class SlotStrategy : public llvm::GCStrategy {
public:
  SlotStrategy() {
    NeededSafePoints = true;
    UsesMetadata = true;
  }
};

// Writes the table of HelixStackMapPrinter.h for slots.
class SlotPrinter : public llvm::GCMetadataPrinter {
  // The number of the stack pointer in DWARF.
  static uint8_t stackPointer(const llvm::Triple &Target) {
    switch (Target.getArch()) {
    case llvm::Triple::x86: return 4;
    case llvm::Triple::x86_64: return 7;
    case llvm::Triple::arm:
    case llvm::Triple::thumb: return 13;
    case llvm::Triple::aarch64: return 31;
    case llvm::Triple::riscv32:
    case llvm::Triple::riscv64: return 2;
    default: return 0;
    }
  }

  using CallLabel = std::pair<const llvm::MCSymbol *, const SlotCall *>;

  // The pieces of every section met so far, numbered in their order.
  struct Layout {
    llvm::DenseMap<const llvm::MCFragment *, unsigned> Order;
    llvm::SmallPtrSet<const llvm::MCSection *, 4> Sections;
  };

  // Labels in the order of the code. LLVM lists the calls before it has placed
  // the blocks, and the runtime searches for a return address by halves.
  static void sortByPlace(std::vector<CallLabel> &Calls, Layout &Seen) {
    const llvm::MCSection &Section = Calls.front().first->getSection();
    if (Seen.Sections.insert(&Section).second) {
      for (const llvm::MCFragment &Fragment : Section) {
        const unsigned Next = Seen.Order.size();
        Seen.Order.try_emplace(&Fragment, Next);
      }
    }
    llvm::stable_sort(Calls, [&](const CallLabel &A, const CallLabel &B) {
      const unsigned X = Seen.Order.lookup(A.first->getFragment());
      const unsigned Y = Seen.Order.lookup(B.first->getFragment());
      return X != Y ? X < Y : A.first->getOffset() < B.first->getOffset();
    });
  }

  // Whether something else than the return address may be last in the frame.
  // Only the subtarget knows, since the features need not be in the IR.
  static bool savesElsewhere(const llvm::Function &F,
                             const llvm::TargetMachine &TM) {
    if (!TM.getTargetTriple().isRISCV()) return false;
    const llvm::TargetSubtargetInfo *Subtarget = TM.getSubtargetImpl(F);
    if (!Subtarget) return true;
    llvm::SmallVector<llvm::StringRef, 32> Features;
    llvm::StringRef(Subtarget->getFeatureString()).split(Features, ',');
    for (llvm::StringRef Feature : Features) {
      if (!Feature.consume_front("+")) continue;
      Feature.consume_front("experimental-");
      if (Feature == "save-restore" || Feature == "v" || Feature == "zcmp" ||
          Feature == "xqccmp" || Feature.contains("zve")) {
        return true;
      }
    }
    return false;
  }

public:
  void finishAssembly(llvm::Module &M, llvm::GCModuleInfo &Info,
                      llvm::AsmPrinter &AP) override {
    const llvm::Triple &Target = AP.TM.getTargetTriple();
    const unsigned Word = Target.isArch64Bit() ? 8 : 4;
    // Where the return address is, seen from the end of the frame that LLVM
    // counts: x86 pushes it behind that, and 32-bit processors save it last.
    // AArch64 frames are walked by their frame pointers instead.
    const uint64_t Return = Target.isX86() || Target.isAArch64() ? 0 : Word;
    const uint8_t StackPointer = stackPointer(Target);
    if (!StackMapWriter::supports(Target) || StackPointer == 0) return;
    StackMapWriter Writer(AP);
    std::lock_guard<std::mutex> Guard(gSlotCalls.Lock);
    // The calls that code generation got
    llvm::DenseMap<const llvm::Function *, size_t> Given;
    for (auto &[Where, Call] : gSlotCalls.Calls) {
      if (Call.Of == &M) Given[Call.In]++;
    }
    Layout Seen;
    for (auto It = Info.funcinfo_begin(); It != Info.funcinfo_end(); ++It) {
      llvm::GCFunctionInfo &FI = **It;
      if (FI.getStrategy().getName() != getStrategy().getName()) continue;
      std::vector<CallLabel> Calls;
      llvm::SmallPtrSet<const SlotCall *, 16> Met;
      for (const llvm::GCPoint &P : FI) {
        auto Found = gSlotCalls.Calls.find(P.Loc.get());
        if (Found == gSlotCalls.Calls.end()) continue;
        if (Found->second.In != &FI.getFunction()) continue;
        Met.insert(&Found->second);
        if (P.Label->isInSection()) Calls.push_back({P.Label, &Found->second});
      }
      // If one is gone, another may stand for both of them.
      const bool Whole = Met.size() == Given.lookup(&FI.getFunction());
      if (Calls.empty()) continue;
      if (AP.OutStreamer->hasRawTextSupport()) {
        llvm::report_fatal_error(
            "HelixSlotRoots: the table can only be written to an object file",
            /*gen_crash_diag=*/false);
      }
      sortByPlace(Calls, Seen);
      llvm::DenseMap<unsigned, int> Place;
      for (auto R = FI.roots_begin(); R != FI.roots_end(); ++R) {
        auto *Name = llvm::cast<llvm::ConstantInt>(
            llvm::cast<llvm::ConstantExpr>(R->Metadata)->getOperand(0));
        Place[static_cast<unsigned>(Name->getZExtValue()) - 1] =
            R->StackOffset;
      }
      const uint64_t Size = FI.getFrameSize();
      const bool Known = Size <= INT32_MAX && Size >= Return &&
                         !Calls.front().second->OddFrame &&
                         !savesElsewhere(FI.getFunction(), AP.TM);
      const llvm::MCSymbol *First = Calls.front().first;
      Writer.beginFunction(First->getSection());
      for (auto &[Label, Call] : Calls) {
        std::vector<StackMapWriter::Root> Roots;
        bool Listed = Known && Whole && !Call->Unlisted;
        auto Add = [&](unsigned Slot, uint64_t Offset, uint16_t Base,
                       bool Derived) {
          auto Found = Place.find(Slot);
          if (Found == Place.end()) {
            Listed = false;
            return;
          }
          int64_t At = Found->second;
          // LLVM keeps the offset and not the register it counts from. Locals
          // lie above the stack pointer, and below the frame pointer, which on
          // x86 points at the word next to the return address.
          if (At < 0 && Target.isX86()) At += static_cast<int64_t>(Size) - Word;
          if (At < 0) {
            Listed = false;
            return;
          }
          At += static_cast<int64_t>(Offset);
          if (At > INT32_MAX) {
            Listed = false;
            return;
          }
          Roots.push_back({static_cast<int32_t>(At), Base, StackPointer,
                           StackMapWriter::kIndirect, Derived});
        };
        for (const SlotCall::Raw &R : Call->Raws) {
          for (uint64_t W = 0; W < R.Count && Listed; W++) {
            Add(R.Slot, R.Offset + W * Word, StackMapWriter::kNoBase, true);
          }
        }
        const unsigned Before = static_cast<unsigned>(Roots.size());
        for (const SlotCall::Ref &R : Call->Refs) {
          Add(R.Slot, 0,
              R.Base < 0 ? StackMapWriter::kNoBase
                         : static_cast<uint16_t>(Before + R.Base),
              R.Derived);
        }
        if (!Listed || Roots.size() >= StackMapWriter::kNoBase) {
          Roots.assign(1, StackMapWriter::kUnlisted);
        }
        const llvm::MCExpr *Offset = llvm::MCBinaryExpr::createSub(
            llvm::MCSymbolRefExpr::create(Label, AP.OutContext),
            llvm::MCSymbolRefExpr::create(First, AP.OutContext), AP.OutContext);
        Writer.addCall(Label, Offset, Known ? Size - Return : UINT64_MAX,
                       Roots);
      }
    }
    // Also those that LLVM removed
    llvm::SmallVector<const llvm::DILocation *, 0> Done;
    for (auto &[Where, Call] : gSlotCalls.Calls) {
      if (Call.Of == &M) Done.push_back(Where);
    }
    for (const llvm::DILocation *Where : Done) gSlotCalls.Calls.erase(Where);
    Writer.finish();
  }
};

inline llvm::GCRegistry::Add<SlotStrategy>
    RegisterSlotStrategy(kSlotStrategy, "Helix root slots");
inline llvm::GCMetadataPrinterRegistry::Add<SlotPrinter>
    RegisterSlotPrinter(kSlotStrategy, "Helix root slots");

} // namespace helix

#endif // SCALANATIVE_HELIX_SLOT_ROOTS_H

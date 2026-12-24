// SPDX-License-Identifier: Apache-2.0
//
// Copyright 2026 Scala Native Contributors
//
// Standalone Helix bitcode optimization pass plugin (`HelixOptimizer`).
// Intentionally separate from `HelixStatepointPlugin.cpp` so statepoint
// lowering stays strictly focused on correctness invariants.
//
// License provenance (Scala Native is Apache-2.0):
//   - Adapted ideas from permissive repos only:
//       * Julia `ElideFreshWriteBarriers` (MIT)
//       * .NET `gcIsWriteBarrierCandidate` (MIT)
//       * LLVM `RewriteStatepointsForGC` / IR utils (Apache-2.0 WITH LLVM-exception)
//   - Null-store card-barrier elision and load-barrier optimizations are
//     clean-room implementations of standard generational GC invariants.
//
// Optimizations:
//   - Cross-BB DominatorTree + LoopInfo hoisting/CSE of
//     `@scalanative_GC_helix_state` loads:
//       * Startup-immutable fields 3..8 (`regionShift`, `heapBase`, `heapSize`,
//         `heapDecodeBase`, `staticDecodeBase`, `csetTable`) hoisted to the
//         outermost loop preheader and CSE'd across dominating BBs without
//         invalidating on safepoints, inline asm, or stores (unless the
//         function itself stores to those fields).
//       * Mutable fields 0, 1, 2, 9, 10 (`evacActive`, `markingActive`,
//         `weakProcFlags`, `cardTable`, `cardTableBias`) CSE'd across
//         safepoint-free dominating regions without invalidating on non-aliasing
//         stores (`alloca`, `addrspace(1)`, distinct globals, card/cset tables).
//   - Backward-reachability pruning of dead `gc.relocate` / `phi` / cast /
//     `gc-live` chains and cycles.
//   - Fresh-alloc SATB pre-write barrier elision (across cold diamond splits
//     that may contain O2-sunk pure address math). Treats `invoke`,
//     `gc.statepoint`, non-leaf `call`, `fence`, and inline asm as terminating
//     the fresh-alloc window. NEVER elides atomic CAS / RMW.
//   - Non-heap SATB barrier elision (`alloca` / constant `GlobalVariable`).
//   - Null-store post-write card-table mark elision (when storing `null` to a
//     ref slot; NEVER elides SATB pre-write barrier on null store).
//   - Null-check-only load barrier elision (forwarding pointers are always
//     non-null).
//   - Generalized duplicate load-barrier elision across safepoint-free
//     dominating regions keyed on `(strippedSlot, strippedVal)`.
//   - Targeted cleanup (`SimplifyCFG`, `EarlyCSE`, `ADCE`) on modified functions.

#include "llvm/ADT/APInt.h"
#include "llvm/ADT/DenseMap.h"
#include "llvm/ADT/DenseSet.h"
#include "llvm/ADT/SmallVector.h"
#include "llvm/Analysis/LoopInfo.h"
#include "llvm/IR/BasicBlock.h"
#include "llvm/IR/CFG.h"
#include "llvm/IR/Constants.h"
#include "llvm/IR/DataLayout.h"
#include "llvm/IR/DerivedTypes.h"
#include "llvm/IR/Dominators.h"
#include "llvm/IR/Function.h"
#include "llvm/IR/IRBuilder.h"
#include "llvm/IR/Instructions.h"
#include "llvm/IR/IntrinsicInst.h"
#include "llvm/IR/Module.h"
#include "llvm/IR/Operator.h"
#include "llvm/IR/PassManager.h"
#include "llvm/IR/Statepoint.h"
#include "llvm/IR/Verifier.h"
#include "llvm/Passes/PassBuilder.h"
#include "llvm/Passes/PassPlugin.h"
#include "llvm/Support/raw_ostream.h"
#include "llvm/Transforms/Scalar/ADCE.h"
#include "llvm/Transforms/Scalar/EarlyCSE.h"
#include "llvm/Transforms/Scalar/SimplifyCFG.h"

#include <cstdlib>
#include <cstring>

using namespace llvm;

namespace {

static bool statsEnabled() {
  static bool Enabled = []() {
    const char *Env = std::getenv("HELIX_OPTIMIZER_STATS");
    return Env && (std::strcmp(Env, "1") == 0 || std::strcmp(Env, "true") == 0);
  }();
  return Enabled;
}

static bool verifyEnabled() {
  static bool Enabled = []() {
    const char *Env = std::getenv("HELIX_OPTIMIZER_VERIFY");
    return Env && (std::strcmp(Env, "1") == 0 || std::strcmp(Env, "true") == 0);
  }();
  return Enabled;
}

struct OptStats {
  unsigned FunctionsVisited = 0;
  unsigned StateLoadsSeen = 0;
  unsigned StateLoadsHoisted = 0;
  unsigned StateLoadsCSEd = 0;
  unsigned RelocsSeen = 0;
  unsigned DeadRelocsPruned = 0;
  unsigned DeadGCLiveNulled = 0;
  unsigned SatbTotal = 0;
  unsigned SatbElidedFresh = 0;
  unsigned SatbElidedNonHeap = 0;
  unsigned SatbSkippedAtomic = 0;
  unsigned SatbSkippedSafepoint = 0;
  unsigned SatbSkippedPriorStore = 0;
  unsigned CardElidedNull = 0;
  unsigned LoadBarriersTotal = 0;
  unsigned LBElidedNullCheck = 0;
  unsigned LBElidedDup = 0;
  unsigned LBSkippedFwdUnsafe = 0;
};

static bool isKnownSafepointFreeName(StringRef Name) {
  if (Name.starts_with("llvm.")) return true;
  if (Name.starts_with("scalanative_GC_helix_load_barrier")) return true;
  if (Name.starts_with("scalanative_GC_helix_satb_")) return true;
  if (Name.starts_with("scalanative_GC_helix_card_")) return true;
  if (Name.starts_with("scalanative_GC_helix_weak_ref_")) return true;
  if (Name.starts_with("scalanative_atomic_")) return true;
  if (Name == "scalanative_GC_helix_pin" ||
      Name == "scalanative_GC_helix_identity_hash_code" ||
      Name == "scalanative_GC_helix_atomic_cas_intptr" ||
      Name == "scalanative_GC_helix_arraycopy_refs" ||
      Name == "scalanative_GC_helix_clone_barrier" ||
      Name == "scalanative_currentThread" ||
      Name == "scalanative_currentThreadInfo" ||
      Name == "scalanative_currentNativeThread" ||
      Name == "scalanative_currentLockStack" ||
      Name == "scalanative_setCurrentLockStack" ||
      Name == "scalanative_currentOSThreadId" ||
      Name == "scalanative_assignCurrentThread" ||
      Name == "scalanative_is_static_object" ||
      Name == "scalanative_errno" ||
      Name == "scalanative_set_errno" ||
      Name == "scalanative_StackOverflowGuards_check" ||
      Name == "scalanative_take_current_exception" ||
      Name == "scalanative_helix_push_stack_roots" ||
      Name == "scalanative_helix_pop_stack_roots") {
    return true;
  }
  return false;
}

static bool isSafepointOrBarrier(const Instruction &I) {
  if (isa<FenceInst>(&I)) return true;
  if (isa<InvokeInst>(&I)) return true;
  if (const auto *CB = dyn_cast<CallBase>(&I)) {
    if (isa<GCStatepointInst>(CB)) return true;
    if (isa<IntrinsicInst>(CB)) return false;
    if (CB->isInlineAsm()) return true;
    if (CB->hasFnAttr("gc-leaf-function")) return false;
    if (const Function *Callee = CB->getCalledFunction()) {
      if (Callee->isIntrinsic()) return false;
      if (Callee->hasFnAttribute("gc-leaf-function")) return false;
      if (isKnownSafepointFreeName(Callee->getName())) return false;
    }
    return true;
  }
  return false;
}

static bool isHelixAllocFunctionName(StringRef Name) {
  return Name == "scalanative_GC_alloc_small" ||
         Name == "scalanative_GC_alloc_large" ||
         Name == "scalanative_GC_alloc_array" ||
         Name == "scalanative_GC_alloc";
}

// Return the Instruction defining the fresh GC allocation if V is directly
// returned by a Helix GC allocator (pre-statepoint call/invoke or
// post-statepoint `gc.result` of a `gc.statepoint` calling that allocator).
// Never traces through `gc.relocate` (since a relocate implies a safepoint
// terminated the fresh-alloc window).
static const Instruction *getFreshAllocInst(const Value *V) {
  if (!V) return nullptr;
  V = V->stripPointerCasts();
  if (const auto *II = dyn_cast<IntrinsicInst>(V)) {
    if (II->getIntrinsicID() == Intrinsic::experimental_gc_result) {
      if (const auto *SP = dyn_cast<GCStatepointInst>(II->getArgOperand(0))) {
        if (const Function *Callee = SP->getActualCalledFunction()) {
          if (isHelixAllocFunctionName(Callee->getName())) {
            return II;
          }
        }
      }
    }
    return nullptr;
  }
  if (const auto *CB = dyn_cast<CallBase>(V)) {
    if (const Function *Callee = CB->getCalledFunction()) {
      if (isHelixAllocFunctionName(Callee->getName())) {
        return CB;
      }
    }
  }
  return nullptr;
}

// Strip addrspacecast / bitcast / GEP to locate the underlying object base.
static const Value *stripToBaseObject(const Value *Ptr) {
  SmallPtrSet<const Value *, 8> Visited;
  while (Ptr && Visited.insert(Ptr).second) {
    if (const auto *ASC = dyn_cast<AddrSpaceCastOperator>(Ptr)) {
      Ptr = ASC->getPointerOperand();
      continue;
    }
    if (const auto *BC = dyn_cast<BitCastOperator>(Ptr)) {
      Ptr = BC->getOperand(0);
      continue;
    }
    if (const auto *GEP = dyn_cast<GEPOperator>(Ptr)) {
      Ptr = GEP->getPointerOperand();
      continue;
    }
    break;
  }
  return Ptr;
}

// Strip addrspacecast / bitcast / all-zero-index GEP to normalize pointer
// identity without changing the addressed byte offset.
static Value *stripPureCastsAndZeroGEPs(Value *Ptr) {
  SmallPtrSet<Value *, 8> Visited;
  while (Ptr && Visited.insert(Ptr).second) {
    if (auto *ASC = dyn_cast<AddrSpaceCastOperator>(Ptr)) {
      Ptr = ASC->getPointerOperand();
      continue;
    }
    if (auto *BC = dyn_cast<BitCastOperator>(Ptr)) {
      Ptr = BC->getOperand(0);
      continue;
    }
    if (auto *GEP = dyn_cast<GEPOperator>(Ptr)) {
      if (GEP->hasAllZeroIndices()) {
        Ptr = GEP->getPointerOperand();
        continue;
      }
    }
    break;
  }
  return Ptr;
}

static bool sameBaseObject(const Value *A, const Value *B) {
  if (!A || !B) return false;
  return stripToBaseObject(A) == stripToBaseObject(B);
}

static bool isAtomicHelperName(StringRef Name) {
  return Name.starts_with("scalanative_atomic_") ||
         Name.starts_with("scalanative_GC_helix_atomic_");
}

static bool isSatbBarrierName(StringRef Name) {
  return Name == "scalanative_GC_helix_satb_barrier" ||
         Name == "scalanative_GC_helix_satb_barrier_wide" ||
         Name == "scalanative_GC_helix_satb_fast" ||
         Name == "scalanative_GC_helix_satb_wide_fast";
}

static bool isLoadBarrierName(StringRef Name) {
  return Name == "scalanative_GC_helix_load_barrier" ||
         Name == "scalanative_GC_helix_load_barrier_wide" ||
         Name == "scalanative_GC_helix_load_barrier_fast" ||
         Name == "scalanative_GC_helix_load_barrier_wide_fast";
}

// HelixBarrierState field layout (matches HelixHeap.h):
//   0: evacActive       (i8,  offset 0)  - mutable
//   1: markingActive    (i8,  offset 1)  - mutable
//   2: weakProcFlags    (i8,  offset 2)  - mutable
//   3: regionShift      (i8,  offset 3)  - startup-immutable
//   4: heapBase         (i64, offset 8)  - startup-immutable
//   5: heapSize         (i64, offset 16) - startup-immutable
//   6: heapDecodeBase   (i64, offset 24) - startup-immutable
//   7: staticDecodeBase (i64, offset 32) - startup-immutable
//   8: csetTable        (ptr, offset 40) - startup-immutable
//   9: cardTable        (ptr, offset 48) - mutable (STW-swappable)
//  10: cardTableBias    (ptr, offset 56) - mutable (STW-swappable)
static constexpr int kHelixStateCardTableIdx = 9;
static constexpr int kHelixStateCardTableBiasIdx = 10;

static bool isImmutableHelixStateField(int Field) {
  return Field >= 3 && Field <= 8;
}

static uint64_t getHelixStateFieldByteOffset(int Field,
                                             const GlobalVariable *GV,
                                             const DataLayout &DL) {
  if (GV) {
    if (auto *ST = dyn_cast<StructType>(GV->getValueType())) {
      if (Field >= 0 && static_cast<unsigned>(Field) < ST->getNumElements()) {
        return DL.getStructLayout(ST)->getElementOffset(Field);
      }
    }
  }
  switch (Field) {
    case 0: return 0;
    case 1: return 1;
    case 2: return 2;
    case 3: return 3;
    case 4: return 8;
    case 5: return 16;
    case 6: return 24;
    case 7: return 32;
    case 8: return 40;
    case 9: return 48;
    case 10: return 56;
    default: return 0;
  }
}

// Extract field index if Ptr addresses a field of `@scalanative_GC_helix_state`.
// Handles LLVM 16-20 -O2 opaque-pointer constant byte-offset GEPs via
// stripAndAccumulateConstantOffsets. Returns -1 if Ptr does not match.
static int getHelixStateField(const Value *Ptr, const DataLayout &DL) {
  if (!Ptr || !Ptr->getType()->isPointerTy()) return -1;
  APInt Offset(DL.getIndexTypeSizeInBits(Ptr->getType()), 0);
  const Value *Base =
      Ptr->stripAndAccumulateConstantOffsets(DL, Offset, /*AllowNonInbounds=*/true);
  const auto *GV = dyn_cast<GlobalVariable>(Base);
  if (!GV || GV->getName() != "scalanative_GC_helix_state") return -1;
  if (Offset.isNegative()) return -1;
  if (Offset.isZero()) return 0;

  uint64_t ByteOff = Offset.getZExtValue();
  if (auto *ST = dyn_cast<StructType>(GV->getValueType())) {
    const StructLayout *SL = DL.getStructLayout(ST);
    for (unsigned i = 0, e = ST->getNumElements(); i < e; ++i) {
      if (SL->getElementOffset(i) == ByteOff) {
        return static_cast<int>(i);
      }
    }
    return -1;
  }

  switch (ByteOff) {
    case 0: return 0;
    case 1: return 1;
    case 2: return 2;
    case 3: return 3;
    case 8: return 4;
    case 16: return 5;
    case 24: return 6;
    case 32: return 7;
    case 40: return 8;
    case 48: return 9;
    case 56: return 10;
    default: return -1;
  }
}

static bool isCardOrCsetTableStore(const StoreInst *SI, const DataLayout &DL) {
  if (SI->isVolatile()) return false;
  AtomicOrdering Ord = SI->getOrdering();
  if (Ord == AtomicOrdering::Release ||
      Ord == AtomicOrdering::AcquireRelease ||
      Ord == AtomicOrdering::SequentiallyConsistent) {
    return false;
  }
  const Value *Base = stripToBaseObject(SI->getPointerOperand());
  if (const auto *BaseLoad = dyn_cast<LoadInst>(Base)) {
    int BaseField = getHelixStateField(BaseLoad->getPointerOperand(), DL);
    if (BaseField == 8 || BaseField == kHelixStateCardTableIdx ||
        BaseField == kHelixStateCardTableBiasIdx) {
      return true;
    }
  }
  return false;
}

static bool storeMayAliasHelixState(const StoreInst *SI, const DataLayout &DL) {
  const Value *Ptr = SI->getPointerOperand();
  if (getHelixStateField(Ptr, DL) >= 0) {
    return true;
  }
  // GC heap pointers (addrspace 1) cannot alias the global barrier state.
  if (Ptr->getType()->isPointerTy() &&
      Ptr->getType()->getPointerAddressSpace() == 1) {
    return false;
  }
  const Value *Base = stripToBaseObject(Ptr);
  // Stack allocas cannot alias `@scalanative_GC_helix_state`.
  if (isa<AllocaInst>(Base)) {
    return false;
  }
  // Distinct named globals cannot alias `@scalanative_GC_helix_state`.
  if (const auto *GV = dyn_cast<GlobalVariable>(Base)) {
    return GV->getName() == "scalanative_GC_helix_state";
  }
  // Card-table / cset-table stores write into tables pointed to by fields
  // 8, 9, or 10 — not into `@scalanative_GC_helix_state` itself.
  if (isCardOrCsetTableStore(SI, DL)) {
    return false;
  }
  // Unresolved addrspace(0) pointer could conservatively alias the global.
  return true;
}

static bool isEligibleStateLoad(const LoadInst *LI) {
  if (LI->isVolatile()) return false;
  AtomicOrdering Ord = LI->getOrdering();
  return Ord == AtomicOrdering::NotAtomic ||
         Ord == AtomicOrdering::Unordered ||
         Ord == AtomicOrdering::Monotonic;
}

static bool funcMayWriteImmutableState(const Function &F,
                                       const DataLayout &DL) {
  for (const BasicBlock &BB : F) {
    for (const Instruction &I : BB) {
      if (const auto *SI = dyn_cast<StoreInst>(&I)) {
        int Field = getHelixStateField(SI->getPointerOperand(), DL);
        if (isImmutableHelixStateField(Field)) return true;
      } else if (const auto *CB = dyn_cast<CallBase>(&I)) {
        if (const Function *Callee = CB->getCalledFunction()) {
          StringRef Name = Callee->getName();
          if (Name == "HelixBarrier_Init" ||
              Name.starts_with("scalanative_GC_init") ||
              Name.starts_with("scalanative_GC_helix_init")) {
            return true;
          }
        }
      }
    }
  }
  return false;
}

static unsigned hoistAndCseHelixStateLoads(Function &F,
                                          DominatorTree &DT,
                                          LoopInfo &LI,
                                          OptStats &Stats) {
  const DataLayout &DL = F.getParent()->getDataLayout();
  GlobalVariable *StateGV =
      F.getParent()->getGlobalVariable("scalanative_GC_helix_state");
  bool AllowImmutableOpt = !funcMayWriteImmutableState(F, DL);

  unsigned Hoisted = 0;
  unsigned CSEd = 0;

  using KeyTy = std::tuple<int, Type *, unsigned>;
  SmallPtrSet<LoadInst *, 16> SynthesizedLoads;

  // Phase 1: Hoist startup-immutable state loads (fields 3..8) out of loops
  // to the outermost loop preheader.
  if (AllowImmutableOpt && StateGV) {
    DenseMap<std::pair<BasicBlock *, KeyTy>, LoadInst *> PreheaderCache;
    SmallVector<std::tuple<LoadInst *, BasicBlock *, int>, 16> ToHoist;

    for (BasicBlock &BB : F) {
      Loop *L = LI.getLoopFor(&BB);
      if (!L) continue;
      BasicBlock *PH = L->getLoopPreheader();
      if (!PH) continue;
      Loop *Outer = L;
      while (Loop *P = Outer->getParentLoop()) {
        if (BasicBlock *OuterPH = P->getLoopPreheader()) {
          Outer = P;
          PH = OuterPH;
        } else {
          break;
        }
      }
      for (Instruction &I : BB) {
        auto *Ld = dyn_cast<LoadInst>(&I);
        if (!Ld || !isEligibleStateLoad(Ld)) continue;
        int Field = getHelixStateField(Ld->getPointerOperand(), DL);
        if (!isImmutableHelixStateField(Field)) continue;
        ToHoist.emplace_back(Ld, PH, Field);
      }
    }

    for (auto &Entry : ToHoist) {
      LoadInst *Ld = std::get<0>(Entry);
      BasicBlock *PH = std::get<1>(Entry);
      int Field = std::get<2>(Entry);
      KeyTy Key(Field, Ld->getType(), static_cast<unsigned>(Ld->getOrdering()));
      auto PHKey = std::make_pair(PH, Key);

      LoadInst *HoistedLd = nullptr;
      auto It = PreheaderCache.find(PHKey);
      if (It != PreheaderCache.end()) {
        HoistedLd = It->second;
      } else {
        IRBuilder<> Builder(PH->getTerminator());
        uint64_t ByteOff = getHelixStateFieldByteOffset(Field, StateGV, DL);
        Value *Ptr = StateGV;
        if (ByteOff != 0) {
          Ptr = Builder.CreateInBoundsGEP(
              Builder.getInt8Ty(), StateGV,
              Builder.getInt64(ByteOff),
              "helix.state.ptr");
        }
        HoistedLd = Builder.CreateLoad(Ld->getType(), Ptr, Ld->getName());
        HoistedLd->setAlignment(Ld->getAlign());
        if (Ld->isAtomic()) {
          HoistedLd->setAtomic(Ld->getOrdering(), Ld->getSyncScopeID());
        }
        PreheaderCache[PHKey] = HoistedLd;
        SynthesizedLoads.insert(HoistedLd);
      }
      Stats.StateLoadsSeen++;
      Ld->replaceAllUsesWith(HoistedLd);
      Ld->eraseFromParent();
      Hoisted++;
    }
  }

  // Phase 2: Cross-BB DominatorTree preorder CSE.
  //   - Immutable fields (3..8): inherited unconditionally from IDom.
  //   - Mutable fields (0, 1, 2, 9, 10): inherited from IDom ONLY when
  //     BB->getSinglePredecessor() == IDom (guarantees no unvisited sibling
  //     path executed a safepoint or aliasing store).
  using CacheTy = SmallDenseMap<KeyTy, LoadInst *, 8>;

  DenseMap<BasicBlock *, CacheTy> ExitImmutable;
  DenseMap<BasicBlock *, CacheTy> ExitMutable;
  SmallVector<LoadInst *, 16> ToErase;

  SmallVector<DomTreeNode *, 32> Stack;
  if (DomTreeNode *Root = DT.getRootNode()) {
    Stack.push_back(Root);
  }

  while (!Stack.empty()) {
    DomTreeNode *Node = Stack.pop_back_val();
    BasicBlock *BB = Node->getBlock();

    CacheTy ImmCache;
    CacheTy MutCache;
    if (DomTreeNode *IDomNode = Node->getIDom()) {
      BasicBlock *IDom = IDomNode->getBlock();
      if (AllowImmutableOpt) {
        auto It = ExitImmutable.find(IDom);
        if (It != ExitImmutable.end()) ImmCache = It->second;
      }
      if (BB->getSinglePredecessor() == IDom) {
        auto It = ExitMutable.find(IDom);
        if (It != ExitMutable.end()) MutCache = It->second;
      }
    }

    for (Instruction &I : *BB) {
      if (isSafepointOrBarrier(I) || isa<AtomicCmpXchgInst>(&I) ||
          isa<AtomicRMWInst>(&I) ||
          (isa<CallBase>(&I) && I.mayWriteToMemory())) {
        MutCache.clear();
        continue;
      }
      if (auto *SI = dyn_cast<StoreInst>(&I)) {
        if (storeMayAliasHelixState(SI, DL)) {
          MutCache.clear();
        }
        continue;
      }
      if (auto *Ld = dyn_cast<LoadInst>(&I)) {
        int Field = getHelixStateField(Ld->getPointerOperand(), DL);
        if (Field < 0) continue;
        if (!SynthesizedLoads.count(Ld)) {
          Stats.StateLoadsSeen++;
        }
        if (!isEligibleStateLoad(Ld)) continue;

        KeyTy Key(Field, Ld->getType(), static_cast<unsigned>(Ld->getOrdering()));
        if (AllowImmutableOpt && isImmutableHelixStateField(Field)) {
          auto It = ImmCache.find(Key);
          if (It != ImmCache.end()) {
            Ld->replaceAllUsesWith(It->second);
            ToErase.push_back(Ld);
            CSEd++;
          } else {
            ImmCache[Key] = Ld;
          }
        } else {
          auto It = MutCache.find(Key);
          if (It != MutCache.end()) {
            Ld->replaceAllUsesWith(It->second);
            ToErase.push_back(Ld);
            CSEd++;
          } else {
            MutCache[Key] = Ld;
          }
        }
      }
    }

    ExitImmutable[BB] = std::move(ImmCache);
    ExitMutable[BB] = std::move(MutCache);

    for (DomTreeNode *Child : *Node) {
      Stack.push_back(Child);
    }
  }

  for (LoadInst *Ld : ToErase) {
    Ld->eraseFromParent();
  }

  Stats.StateLoadsHoisted += Hoisted;
  Stats.StateLoadsCSEd += CSEd;
  return Hoisted + CSEd;
}

static bool isGCLiveBundleUse(const Use &U) {
  auto *CB = dyn_cast<CallBase>(U.getUser());
  if (!CB || !isa<GCStatepointInst>(CB)) return false;
  auto Bundle = CB->getOperandBundle(LLVMContext::OB_gc_live);
  if (!Bundle.has_value()) return false;
  const unsigned Idx = U.getOperandNo();
  const Use *Begin = Bundle->Inputs.begin();
  const Use *End = Bundle->Inputs.end();
  const Use *ThisUse = &CB->getOperandUse(Idx);
  return ThisUse >= Begin && ThisUse < End;
}

static bool isTransparentRelocNode(const Instruction *I) {
  return isa<PHINode>(I) || isa<AddrSpaceCastInst>(I) || isa<BitCastInst>(I);
}

static void markBundleIdxLive(const GCStatepointInst *SP, unsigned Idx,
                              const DenseSet<Instruction *> &CandidateNodes,
                              DenseSet<Instruction *> &LiveNodes,
                              SmallVectorImpl<Instruction *> &Worklist) {
  auto Bundle = SP->getOperandBundle(LLVMContext::OB_gc_live);
  if (!Bundle.has_value()) return;
  if (Idx >= Bundle->Inputs.size()) return;
  Value *V = Bundle->Inputs[Idx].get();
  if (auto *Inst = dyn_cast<Instruction>(V)) {
    if (CandidateNodes.count(Inst) && LiveNodes.insert(Inst).second) {
      Worklist.push_back(Inst);
    }
  }
}

static unsigned pruneDeadRelocateChains(Function &F, OptStats &Stats) {
  SmallVector<GCRelocateInst *, 32> AllRelocs;
  SmallVector<GCStatepointInst *, 32> AllSPs;
  for (BasicBlock &BB : F) {
    for (Instruction &I : BB) {
      if (auto *RI = dyn_cast<GCRelocateInst>(&I)) {
        AllRelocs.push_back(RI);
      } else if (auto *SP = dyn_cast<GCStatepointInst>(&I)) {
        AllSPs.push_back(SP);
      }
    }
  }
  if (AllRelocs.empty()) return 0;
  Stats.RelocsSeen += AllRelocs.size();

  // Forward-collect all candidate instructions reachable from GCRelocateInsts
  // through PHINodes and pure casts (`addrspacecast`/`bitcast`).
  DenseSet<Instruction *> CandidateNodes;
  SmallVector<Instruction *, 32> FwdWorklist;
  for (GCRelocateInst *RI : AllRelocs) {
    if (CandidateNodes.insert(RI).second) {
      FwdWorklist.push_back(RI);
    }
  }
  while (!FwdWorklist.empty()) {
    Instruction *Cur = FwdWorklist.pop_back_val();
    for (Use &U : Cur->uses()) {
      if (isGCLiveBundleUse(U)) continue;
      if (auto *UsrI = dyn_cast<Instruction>(U.getUser())) {
        if (isTransparentRelocNode(UsrI) &&
            CandidateNodes.insert(UsrI).second) {
          FwdWorklist.push_back(UsrI);
        }
      }
    }
  }

  // Seed backward liveness from candidate nodes that have at least one real
  // use outside `gc-live` operand bundles and outside `CandidateNodes`.
  DenseSet<Instruction *> LiveNodes;
  SmallVector<Instruction *, 32> Worklist;
  for (Instruction *Node : CandidateNodes) {
    bool HasRealUse = false;
    for (Use &U : Node->uses()) {
      if (isGCLiveBundleUse(U)) continue;
      auto *UsrI = dyn_cast<Instruction>(U.getUser());
      if (UsrI && CandidateNodes.count(UsrI)) continue;
      HasRealUse = true;
      break;
    }
    if (HasRealUse && LiveNodes.insert(Node).second) {
      Worklist.push_back(Node);
    }
  }

  // Walk backward through GCRelocateInsts, PHINodes, and pure casts.
  while (!Worklist.empty()) {
    Instruction *Cur = Worklist.pop_back_val();
    if (auto *RI = dyn_cast<GCRelocateInst>(Cur)) {
      Value *Tok = RI->getOperand(0);
      unsigned BaseIdx = RI->getBasePtrIndex();
      unsigned DerIdx = RI->getDerivedPtrIndex();
      if (auto *SP = dyn_cast<GCStatepointInst>(Tok)) {
        markBundleIdxLive(SP, BaseIdx, CandidateNodes, LiveNodes, Worklist);
        markBundleIdxLive(SP, DerIdx, CandidateNodes, LiveNodes, Worklist);
      } else if (auto *LPI = dyn_cast<LandingPadInst>(Tok)) {
        BasicBlock *LPBB = LPI->getParent();
        for (BasicBlock *Pred : predecessors(LPBB)) {
          if (auto *InvSP = dyn_cast<GCStatepointInst>(Pred->getTerminator())) {
            markBundleIdxLive(InvSP, BaseIdx, CandidateNodes, LiveNodes,
                              Worklist);
            markBundleIdxLive(InvSP, DerIdx, CandidateNodes, LiveNodes,
                              Worklist);
          }
        }
      }
    } else if (auto *PN = dyn_cast<PHINode>(Cur)) {
      for (Value *InVal : PN->incoming_values()) {
        if (auto *InI = dyn_cast<Instruction>(InVal)) {
          if (CandidateNodes.count(InI) && LiveNodes.insert(InI).second) {
            Worklist.push_back(InI);
          }
        }
      }
    } else if (isa<AddrSpaceCastInst>(Cur) || isa<BitCastInst>(Cur)) {
      if (auto *OpI = dyn_cast<Instruction>(Cur->getOperand(0))) {
        if (CandidateNodes.count(OpI) && LiveNodes.insert(OpI).second) {
          Worklist.push_back(OpI);
        }
      }
    }
  }

  SmallVector<Instruction *, 32> DeadNodes;
  DenseSet<Value *> DeadSet;
  for (Instruction *Node : CandidateNodes) {
    if (!LiveNodes.count(Node)) {
      DeadNodes.push_back(Node);
      DeadSet.insert(Node);
    }
  }
  if (DeadNodes.empty()) return 0;

  Type *PtrAS1 = PointerType::get(F.getContext(), 1);
  Constant *NullAS1 = ConstantPointerNull::get(cast<PointerType>(PtrAS1));

  // First compute the transitive Pinned set BEFORE mutating any gc-live
  // operand: only ptr addrspace(1) gc-live bundle uses are eligible to be
  // nulled; any other external use (including non-PtrAS1 gc-live uses) pins
  // the node and transitively pins its operands in DeadSet.
  DenseSet<Instruction *> Pinned;
  SmallVector<Instruction *, 16> PinWorklist;
  for (Instruction *Node : DeadNodes) {
    for (Use &U : Node->uses()) {
      if (DeadSet.count(U.getUser())) continue;
      if (isGCLiveBundleUse(U) && Node->getType() == PtrAS1) continue;
      if (Pinned.insert(Node).second) {
        PinWorklist.push_back(Node);
      }
      break;
    }
  }
  while (!PinWorklist.empty()) {
    Instruction *Cur = PinWorklist.pop_back_val();
    for (Value *Op : Cur->operands()) {
      if (auto *OpI = dyn_cast<Instruction>(Op)) {
        if (DeadSet.count(OpI) && Pinned.insert(OpI).second) {
          PinWorklist.push_back(OpI);
        }
      }
    }
  }

  SmallVector<Instruction *, 32> Erasable;
  DenseSet<Value *> ErasableSet;
  SmallVector<bool, 32> IsDeadReloc;
  for (Instruction *Node : DeadNodes) {
    if (!Pinned.count(Node)) {
      Erasable.push_back(Node);
      ErasableSet.insert(Node);
      IsDeadReloc.push_back(isa<GCRelocateInst>(Node));
    }
  }
  if (Erasable.empty()) return 0;

  // Now safely null gc-live ptr addrspace(1) operands referencing Erasable.
  for (GCStatepointInst *SP : AllSPs) {
    auto Bundle = SP->getOperandBundle(LLVMContext::OB_gc_live);
    if (!Bundle.has_value()) continue;
    unsigned StartIdx =
        static_cast<unsigned>(Bundle->Inputs.begin() - SP->op_begin());
    for (unsigned i = 0, e = Bundle->Inputs.size(); i < e; ++i) {
      Value *V = Bundle->Inputs[i].get();
      if (ErasableSet.count(V) && V->getType() == PtrAS1) {
        SP->setOperand(StartIdx + i, NullAS1);
        Stats.DeadGCLiveNulled++;
      }
    }
  }

  // Break cycles only among provably unreferenced dead nodes.
  for (Instruction *Node : Erasable) {
    Node->dropAllReferences();
  }
  unsigned Pruned = 0;
  unsigned ErasedCount = 0;
  for (size_t i = 0; i < Erasable.size(); ++i) {
    Instruction *Node = Erasable[i];
    if (Node->use_empty()) {
      if (IsDeadReloc[i]) {
        Pruned++;
      }
      Node->eraseFromParent();
      ErasedCount++;
    }
  }
  Stats.DeadRelocsPruned += Pruned;
  return ErasedCount;
}

// Check whether any instruction in MergeBB (before the next safepoint) performs
// an atomic CAS or RMW on Slot (or conservatively on the same base object).
static bool mergeBlockHasAtomicOnSlot(const BasicBlock *MergeBB,
                                      const Value *Slot) {
  for (const Instruction &I : *MergeBB) {
    if (const auto *CX = dyn_cast<AtomicCmpXchgInst>(&I)) {
      if (CX->getPointerOperand() == Slot ||
          sameBaseObject(CX->getPointerOperand(), Slot)) {
        return true;
      }
    } else if (const auto *RMW = dyn_cast<AtomicRMWInst>(&I)) {
      if (RMW->getPointerOperand() == Slot ||
          sameBaseObject(RMW->getPointerOperand(), Slot)) {
        return true;
      }
    } else if (const auto *CB = dyn_cast<CallBase>(&I)) {
      if (const Function *Callee = CB->getCalledFunction()) {
        if (isAtomicHelperName(Callee->getName())) {
          return true;
        }
      }
      if (isSafepointOrBarrier(I)) {
        break;
      }
    } else if (isSafepointOrBarrier(I)) {
      break;
    }
  }
  return false;
}

static bool isColdSatbBlock(const BasicBlock *Mid,
                            const BasicBlock *Entry,
                            const BasicBlock *MergeBB,
                            const CallInst *&OutCI) {
  if (Mid->getSinglePredecessor() != Entry) return false;
  auto It = Mid->begin();
  const CallInst *FoundCI = nullptr;
  while (It != Mid->end()) {
    if (isa<AddrSpaceCastInst>(&*It) || isa<BitCastInst>(&*It) ||
        isa<GetElementPtrInst>(&*It)) {
      ++It;
      continue;
    }
    if (const auto *CI = dyn_cast<CallInst>(&*It)) {
      const Function *Callee = CI->getCalledFunction();
      if (!Callee || !isSatbBarrierName(Callee->getName())) return false;
      FoundCI = CI;
      ++It;
      break;
    }
    return false;
  }
  if (!FoundCI || It == Mid->end()) return false;
  const auto *BI = dyn_cast<BranchInst>(&*It);
  if (!BI || !BI->isUnconditional() || BI->getSuccessor(0) != MergeBB) {
    return false;
  }
  OutCI = FoundCI;
  return true;
}

// Verify that between AllocInst and StopBefore (in PredBB, or walking back
// across up to MaxHops simple single-entry/diamond predecessors):
//   - No safepoint / invoke / non-leaf call / fence / inline asm occurs.
//   - No atomic CAS / RMW occurs on BaseObj.
//   - No prior store writes to BaseObj's Slot (or any unknown/aliasing offset),
//     proving `*Slot` is still freshly zero-initialized (`null`).
static bool isFreshZeroedSlot(const Instruction *AllocInst,
                              const Value *BaseObj,
                              const Value *Slot,
                              const BasicBlock *PredBB,
                              OptStats &Stats) {
  const DataLayout &DL = AllocInst->getModule()->getDataLayout();
  const BasicBlock *AllocBB = AllocInst->getParent();
  const BasicBlock *CurBB = PredBB;
  const BasicBlock *ChildBB = nullptr;

  for (unsigned Hop = 0; Hop < 8; ++Hop) {
    bool ReachedAlloc = (CurBB == AllocBB);
    auto It = CurBB->rbegin();
    auto End = CurBB->rend();
    for (; It != End; ++It) {
      const Instruction &I = *It;
      if (&I == AllocInst) {
        if (const auto *Inv = dyn_cast<InvokeInst>(AllocInst)) {
          if (ChildBB && ChildBB != Inv->getNormalDest()) {
            return false;
          }
        }
        return true;
      }
      if (isa<AtomicCmpXchgInst>(&I) || isa<AtomicRMWInst>(&I)) {
        Stats.SatbSkippedAtomic++;
        return false;
      }
      if (const auto *CB = dyn_cast<CallBase>(&I)) {
        if (const Function *Callee = CB->getCalledFunction()) {
          if (isAtomicHelperName(Callee->getName())) {
            Stats.SatbSkippedAtomic++;
            return false;
          }
        }
      }
      if (isSafepointOrBarrier(I)) {
        Stats.SatbSkippedSafepoint++;
        return false;
      }
      if (const auto *SI = dyn_cast<StoreInst>(&I)) {
        if (SI->getPointerOperand() == Slot) {
          Stats.SatbSkippedPriorStore++;
          return false;
        }
        if (stripToBaseObject(SI->getValueOperand()) == BaseObj) {
          Stats.SatbSkippedPriorStore++;
          return false;
        }
        const Value *SPtr = SI->getPointerOperand();
        if (stripToBaseObject(SPtr) == BaseObj) {
          bool Disjoint = false;
          if (SPtr->getType()->isPointerTy() &&
              Slot->getType()->isPointerTy()) {
            APInt SOff(DL.getIndexTypeSizeInBits(SPtr->getType()), 0);
            APInt TOff(DL.getIndexTypeSizeInBits(Slot->getType()), 0);
            const Value *SBase = SPtr->stripAndAccumulateConstantOffsets(
                DL, SOff, /*AllowNonInbounds=*/true);
            const Value *TBase = Slot->stripAndAccumulateConstantOffsets(
                DL, TOff, /*AllowNonInbounds=*/true);
            if (SBase == TBase && !SOff.isNegative() && !TOff.isNegative()) {
              uint64_t SStart = SOff.getZExtValue();
              uint64_t SSize =
                  DL.getTypeStoreSize(SI->getValueOperand()->getType());
              uint64_t TStart = TOff.getZExtValue();
              uint64_t TSize = DL.getPointerSize();
              if ((SStart <= TStart && SSize <= TStart - SStart) ||
                  (TStart <= SStart && TSize <= SStart - TStart)) {
                Disjoint = true;
              }
            }
          }
          if (!Disjoint) {
            Stats.SatbSkippedPriorStore++;
            return false;
          }
        }
        continue;
      }
      if (I.mayWriteToMemory()) {
        Stats.SatbSkippedPriorStore++;
        return false;
      }
    }
    if (ReachedAlloc) {
      return false;
    }

    if (const BasicBlock *UP = CurBB->getUniquePredecessor()) {
      ChildBB = CurBB;
      CurBB = UP;
      continue;
    }
    SmallVector<const BasicBlock *, 4> Preds(predecessors(CurBB));
    if (Preds.size() == 2) {
      const BasicBlock *A = Preds[0];
      const BasicBlock *B = Preds[1];
      const CallInst *DummyCI = nullptr;
      if (isColdSatbBlock(A, B, CurBB, DummyCI)) {
        ChildBB = CurBB;
        CurBB = B;
        continue;
      }
      if (isColdSatbBlock(B, A, CurBB, DummyCI)) {
        ChildBB = CurBB;
        CurBB = A;
        continue;
      }
    }
    return false;
  }
  return false;
}

static void eraseIfTriviallyDead(Instruction *I) {
  if (!I) return;
  SmallVector<Instruction *, 8> Worklist;
  SmallPtrSet<Instruction *, 16> Queued;
  Worklist.push_back(I);
  Queued.insert(I);
  while (!Worklist.empty()) {
    Instruction *Cur = Worklist.pop_back_val();
    if (!Cur || !Cur->getParent() || !Cur->use_empty() ||
        Cur->mayHaveSideEffects() || Cur->isTerminator()) {
      continue;
    }
    SmallVector<Instruction *, 4> Ops;
    for (Use &U : Cur->operands()) {
      if (auto *OpI = dyn_cast<Instruction>(U.get())) {
        if (OpI != Cur && OpI->getParent() && Queued.insert(OpI).second) {
          Ops.push_back(OpI);
        }
      }
    }
    Cur->eraseFromParent();
    for (Instruction *OpI : Ops) {
      Worklist.push_back(OpI);
    }
  }
}

static unsigned elideWriteBarriers(Function &F, OptStats &Stats) {
  const DataLayout &DL = F.getParent()->getDataLayout();
  unsigned Changed = 0;

  // 1. SATB pre-write barrier elision (fresh-alloc & non-heap only; NEVER on null store).
  SmallVector<CallInst *, 32> SatbCalls;
  for (BasicBlock &BB : F) {
    for (Instruction &I : BB) {
      if (auto *CI = dyn_cast<CallInst>(&I)) {
        if (const Function *Callee = CI->getCalledFunction()) {
          if (isSatbBarrierName(Callee->getName())) {
            SatbCalls.push_back(CI);
          }
        }
      }
    }
  }
  Stats.SatbTotal += SatbCalls.size();

  for (CallInst *CI : SatbCalls) {
    if (CI->getNumOperands() < 1) continue;
    Value *Slot = CI->getArgOperand(0);
    BasicBlock *ColdBB = CI->getParent();

    BasicBlock *PredBB = ColdBB->getSinglePredecessor();
    if (!PredBB) continue;

    // Allow O2-sunk pure address computations (`gep`/`addrspacecast`/`bitcast`)
    // before CI inside the single-predecessor cold block.
    auto It = ColdBB->begin();
    while (It != ColdBB->end() && &*It != CI) {
      if (!isa<AddrSpaceCastInst>(&*It) && !isa<BitCastInst>(&*It) &&
          !isa<GetElementPtrInst>(&*It)) {
        It = ColdBB->end();
        break;
      }
      ++It;
    }
    if (It == ColdBB->end()) continue;
    ++It;
    if (It == ColdBB->end()) continue;
    auto *ColdBr = dyn_cast<BranchInst>(&*It);
    if (!ColdBr || !ColdBr->isUnconditional()) continue;
    BasicBlock *MergeBB = ColdBr->getSuccessor(0);

    auto *PredBr = dyn_cast<BranchInst>(PredBB->getTerminator());
    if (!PredBr || !PredBr->isConditional()) continue;
    bool TrueIsCold = (PredBr->getSuccessor(0) == ColdBB &&
                       PredBr->getSuccessor(1) == MergeBB);
    bool FalseIsCold = (PredBr->getSuccessor(1) == ColdBB &&
                        PredBr->getSuccessor(0) == MergeBB);
    if (!TrueIsCold && !FalseIsCold) continue;

    // Never elide atomic CAS / RMW barriers.
    if (mergeBlockHasAtomicOnSlot(MergeBB, Slot)) {
      Stats.SatbSkippedAtomic++;
      continue;
    }

    const Value *BaseObj = stripToBaseObject(Slot);
    bool Elide = false;
    bool IsNonHeap = false;

    // Case A: Non-heap target (alloca / read-only constant global).
    if (isa<AllocaInst>(BaseObj)) {
      Elide = true;
      IsNonHeap = true;
    } else if (const auto *GV = dyn_cast<GlobalVariable>(BaseObj)) {
      if (GV->isConstant()) {
        Elide = true;
        IsNonHeap = true;
      }
    }

    // Case B: Freshly allocated object with zero-initialized untouched slot.
    if (!Elide) {
      if (const Instruction *AllocInst = getFreshAllocInst(BaseObj)) {
        if (isFreshZeroedSlot(AllocInst, BaseObj, Slot, PredBB, Stats)) {
          Elide = true;
        }
      }
    }

    if (!Elide) continue;

    Value *Cond = PredBr->getCondition();
    MergeBB->removePredecessor(ColdBB);
    BranchInst::Create(MergeBB, PredBr);
    PredBr->eraseFromParent();
    ColdBB->dropAllReferences();
    while (!ColdBB->empty()) {
      ColdBB->back().eraseFromParent();
    }
    ColdBB->eraseFromParent();

    if (auto *CondI = dyn_cast<Instruction>(Cond)) {
      eraseIfTriviallyDead(CondI);
    }

    if (IsNonHeap) {
      Stats.SatbElidedNonHeap++;
    } else {
      Stats.SatbElidedFresh++;
    }
    Changed++;
  }

  // 2. Clean-room post-write card-table mark elision on null stores:
  //    `store atomic ptr addrspace(1) null, ptr %Slot` immediately followed by
  //    the card-table dirtying pattern (`ptrtoint %Slot` -> `lshr 9` ->
  //    load `@scalanative_GC_helix_state[10]` (cardTableBias) -> `gep` -> `store atomic i8 1`).
  SmallVector<StoreInst *, 16> DeadCardStores;
  for (BasicBlock &BB : F) {
    StoreInst *LastNullStore = nullptr;
    for (Instruction &I : BB) {
      if (isSafepointOrBarrier(I)) {
        LastNullStore = nullptr;
        continue;
      }
      if (auto *SI = dyn_cast<StoreInst>(&I)) {
        if (isa<ConstantPointerNull>(SI->getValueOperand()) &&
            SI->getValueOperand()->getType()->isPointerTy() &&
            SI->getValueOperand()->getType()->getPointerAddressSpace() == 1) {
          LastNullStore = SI;
          continue;
        }
        if (LastNullStore) {
          if (auto *CI = dyn_cast<ConstantInt>(SI->getValueOperand())) {
            if (CI->getBitWidth() == 8 && CI->equalsInt(1)) {
              if (auto *CardGEP = dyn_cast<GEPOperator>(SI->getPointerOperand())) {
                if (auto *BaseLoad = dyn_cast<LoadInst>(CardGEP->getPointerOperand())) {
                  if (getHelixStateField(BaseLoad->getPointerOperand(), DL) == kHelixStateCardTableBiasIdx &&
                      CardGEP->getNumIndices() == 1) {
                    if (auto *Shift = dyn_cast<BinaryOperator>(CardGEP->idx_begin()->get())) {
                      if (Shift->getOpcode() == Instruction::LShr) {
                        if (auto *PTI = dyn_cast<PtrToIntInst>(Shift->getOperand(0))) {
                          if (PTI->getPointerOperand() == LastNullStore->getPointerOperand()) {
                            DeadCardStores.push_back(SI);
                          }
                        }
                      }
                    }
                  }
                }
              }
            }
          }
          LastNullStore = nullptr;
        }
      }
    }
  }
  for (StoreInst *SI : DeadCardStores) {
    Instruction *Addr = dyn_cast<Instruction>(SI->getPointerOperand());
    SI->eraseFromParent();
    if (Addr) eraseIfTriviallyDead(Addr);
    Stats.CardElidedNull++;
    Changed++;
  }

  return Changed;
}

static bool isOnlyNullChecks(const Value *V) {
  SmallVector<const Value *, 8> Worklist;
  SmallPtrSet<const Value *, 16> Visited;
  Worklist.push_back(V);
  Visited.insert(V);
  bool SawNullCheck = false;

  while (!Worklist.empty()) {
    const Value *Cur = Worklist.pop_back_val();
    for (const Use &U : Cur->uses()) {
      const User *Usr = U.getUser();
      if (const auto *IC = dyn_cast<ICmpInst>(Usr)) {
        if (!IC->isEquality()) return false;
        const Value *Other = (IC->getOperand(0) == Cur) ? IC->getOperand(1) : IC->getOperand(0);
        if (isa<ConstantPointerNull>(Other)) {
          SawNullCheck = true;
          continue;
        }
        return false;
      }
      if (isa<BitCastOperator>(Usr) || isa<AddrSpaceCastOperator>(Usr)) {
        if (Visited.insert(Usr).second) {
          Worklist.push_back(Usr);
        }
        continue;
      }
      return false;
    }
  }
  return SawNullCheck;
}

// Return true if any use reads word 0 (object header / type / vtable word)
// where Helix stores forwarding pointers during concurrent evacuation.
static bool readsHeaderWordUnsafe(const Value *V) {
  SmallVector<const Value *, 8> Worklist;
  SmallPtrSet<const Value *, 16> Visited;
  Worklist.push_back(V);
  Visited.insert(V);

  while (!Worklist.empty()) {
    const Value *Cur = Worklist.pop_back_val();
    for (const Use &U : Cur->uses()) {
      const User *Usr = U.getUser();
      if (const auto *LI = dyn_cast<LoadInst>(Usr)) {
        if (LI->getPointerOperand() == Cur) return true;
        continue;
      }
      if (const auto *GEP = dyn_cast<GEPOperator>(Usr)) {
        if (GEP->getPointerOperand() == Cur && GEP->hasAllZeroIndices()) {
          if (Visited.insert(GEP).second) Worklist.push_back(GEP);
        }
        continue;
      }
      if (isa<BitCastOperator>(Usr) || isa<AddrSpaceCastOperator>(Usr)) {
        if (Visited.insert(Usr).second) Worklist.push_back(Usr);
        continue;
      }
    }
  }
  return false;
}

struct MatchedLoadBarrier {
  CallInst *CI = nullptr;
  Instruction *Cast = nullptr;
  BasicBlock *PredBB = nullptr;
  BasicBlock *ColdBB = nullptr;
  BasicBlock *MergeBB = nullptr;
  BranchInst *PredBr = nullptr;
  PHINode *MergePhi = nullptr;
  Value *OrigVal = nullptr;
  Value *Slot = nullptr;
};

static bool matchLoadBarrierDiamond(CallInst *CI, MatchedLoadBarrier &M) {
  if (CI->arg_size() < 2) return false;
  BasicBlock *ColdBB = CI->getParent();
  BasicBlock *PredBB = ColdBB->getSinglePredecessor();
  if (!PredBB) return false;
  auto It = ColdBB->begin();
  while (It != ColdBB->end() && &*It != CI) {
    if (!isa<AddrSpaceCastInst>(&*It) && !isa<BitCastInst>(&*It) &&
        !isa<GetElementPtrInst>(&*It)) {
      return false;
    }
    ++It;
  }
  if (It == ColdBB->end()) return false;
  ++It;
  if (It == ColdBB->end()) return false;

  // Optional `addrspacecast` or `bitcast` between the barrier call and the
  // branch to MergeBB (handles both addrspace(1) statepoint IR and
  // addrspace(0) non-statepoint IR).
  Instruction *ResultInst = CI;
  Instruction *Cast = nullptr;
  if (auto *ASC = dyn_cast<AddrSpaceCastInst>(&*It)) {
    if (ASC->getPointerOperand() != CI) return false;
    Cast = ASC;
    ResultInst = ASC;
    ++It;
  } else if (auto *BC = dyn_cast<BitCastInst>(&*It)) {
    if (BC->getOperand(0) != CI) return false;
    Cast = BC;
    ResultInst = BC;
    ++It;
  }
  if (It == ColdBB->end()) return false;
  auto *ColdBr = dyn_cast<BranchInst>(&*It);
  if (!ColdBr || !ColdBr->isUnconditional()) return false;
  BasicBlock *MergeBB = ColdBr->getSuccessor(0);
  if (!MergeBB->hasNPredecessorsOrMore(2)) return false;

  auto *PredBr = dyn_cast<BranchInst>(PredBB->getTerminator());
  if (!PredBr || !PredBr->isConditional()) return false;
  bool TrueIsCold = (PredBr->getSuccessor(0) == ColdBB &&
                     PredBr->getSuccessor(1) == MergeBB);
  bool FalseIsCold = (PredBr->getSuccessor(1) == ColdBB &&
                      PredBr->getSuccessor(0) == MergeBB);
  if (!TrueIsCold && !FalseIsCold) return false;

  if (!ResultInst->hasOneUse()) return false;
  auto *MergePhi = dyn_cast<PHINode>(*ResultInst->user_begin());
  if (!MergePhi || MergePhi->getParent() != MergeBB) return false;
  int PredIdx = MergePhi->getBasicBlockIndex(PredBB);
  int ColdIdx = MergePhi->getBasicBlockIndex(ColdBB);
  if (PredIdx < 0 || ColdIdx < 0) return false;
  if (MergePhi->getIncomingValue(ColdIdx) != ResultInst) return false;

  M.CI = CI;
  M.Cast = Cast;
  M.PredBB = PredBB;
  M.ColdBB = ColdBB;
  M.MergeBB = MergeBB;
  M.PredBr = PredBr;
  M.MergePhi = MergePhi;
  M.OrigVal = MergePhi->getIncomingValue(PredIdx);
  M.Slot = CI->getArgOperand(1);
  return true;
}

static void removeLoadBarrierDiamond(MatchedLoadBarrier &M, Value *Replacement) {
  Value *Cond = M.PredBr->getCondition();
  M.MergeBB->removePredecessor(M.ColdBB, /*KeepOneInputPHIs=*/true);
  BranchInst::Create(M.MergeBB, M.PredBr);
  M.PredBr->eraseFromParent();
  M.ColdBB->dropAllReferences();
  while (!M.ColdBB->empty()) {
    M.ColdBB->back().eraseFromParent();
  }
  M.ColdBB->eraseFromParent();

  if (M.MergePhi->getNumIncomingValues() == 1) {
    M.MergePhi->replaceAllUsesWith(Replacement);
    M.MergePhi->eraseFromParent();
  } else if (Replacement != M.OrigVal) {
    int PredIdx = M.MergePhi->getBasicBlockIndex(M.PredBB);
    if (PredIdx >= 0) {
      M.MergePhi->setIncomingValue(PredIdx, Replacement);
    }
  }

  if (auto *CondI = dyn_cast<Instruction>(Cond)) {
    eraseIfTriviallyDead(CondI);
  }
}

static bool isDisjointFromStore(const Value *Slot,
                                const Value *StoreBase) {
  const Value *SlotBase = stripToBaseObject(Slot);
  if (isa<AllocaInst>(StoreBase)) {
    return (Slot->getType()->isPointerTy() &&
            Slot->getType()->getPointerAddressSpace() == 1) ||
           (isa<AllocaInst>(SlotBase) && SlotBase != StoreBase);
  }
  if (const auto *GV = dyn_cast<GlobalVariable>(StoreBase)) {
    if (GV->getName() == "scalanative_GC_helix_state") return false;
    return (Slot->getType()->isPointerTy() &&
            Slot->getType()->getPointerAddressSpace() == 1) ||
           (isa<GlobalVariable>(SlotBase) && SlotBase != GV);
  }
  return false;
}

static unsigned elideLoadBarriers(Function &F,
                                  DominatorTree &DT,
                                  OptStats &Stats) {
  const DataLayout &DL = F.getParent()->getDataLayout();
  unsigned Changed = 0;

  SmallVector<CallInst *, 32> LBCalls;
  for (BasicBlock &BB : F) {
    for (Instruction &I : BB) {
      if (auto *CI = dyn_cast<CallInst>(&I)) {
        if (const Function *Callee = CI->getCalledFunction()) {
          if (isLoadBarrierName(Callee->getName())) {
            LBCalls.push_back(CI);
          }
        }
      }
    }
  }
  Stats.LoadBarriersTotal += LBCalls.size();

  // 1. Null-check-only load-barrier elision (and track header/fwd-unsafe skips).
  //    Handles both classic/optional-cast diamonds AND post-O2 calls where
  //    LLVM sunk `icmp eq/ne ..., null` into the cold block.
  DenseSet<CallInst *> Erased;
  DenseMap<BasicBlock *, MatchedLoadBarrier> BarrierByMergeBB;
  for (CallInst *CI : LBCalls) {
    MatchedLoadBarrier M;
    if (matchLoadBarrierDiamond(CI, M)) {
      if (isOnlyNullChecks(M.MergePhi)) {
        removeLoadBarrierDiamond(M, M.OrigVal);
        Erased.insert(CI);
        Stats.LBElidedNullCheck++;
        Changed++;
        continue;
      }
      if (readsHeaderWordUnsafe(M.MergePhi)) {
        Stats.LBSkippedFwdUnsafe++;
      }
      BarrierByMergeBB.try_emplace(M.MergeBB, M);
      continue;
    }

    // Direct call-level null-check-only elision (e.g., O2 sunk the null
    // compare into the cold block). Forwarding pointers are always non-null.
    if (CI->arg_size() >= 2 &&
        CI->getArgOperand(0)->getType() == CI->getType() &&
        isOnlyNullChecks(CI)) {
      CI->replaceAllUsesWith(CI->getArgOperand(0));
      CI->eraseFromParent();
      Erased.insert(CI);
      Stats.LBElidedNullCheck++;
      Changed++;
      continue;
    }

    if (readsHeaderWordUnsafe(CI)) {
      Stats.LBSkippedFwdUnsafe++;
    }
  }

  if (Changed > 0) {
    DT.recalculate(F);
  }

  // 2. Generalized duplicate and chained load-barrier elision across
  //    safepoint-free dominating regions. Tracks BOTH:
  //      - Diamond MergePHIs keyed on `(strippedSlot, strippedVal)`.
  //      - Direct load-barrier CallInsts (handles post-O2 JumpThreading/GVN
  //        merging two barrier cold blocks into one) keyed on
  //        `(strippedSlot, strippedVal)` AND a `ForwardedVals` map so
  //        chained `lb(lb(v, s), s2)` is immediately folded to the first call.
  using LBKeyTy = std::pair<Value *, Value *>;
  using LBCacheTy = SmallDenseMap<LBKeyTy, PHINode *, 8>;
  using LBCallCacheTy = SmallDenseMap<LBKeyTy, CallInst *, 8>;
  using LBForwardedMapTy = SmallDenseMap<Value *, CallInst *, 8>;

  struct BBCache {
    LBCacheTy Phis;
    LBCallCacheTy Calls;
    LBForwardedMapTy ForwardedVals;

    void clear() {
      Phis.clear();
      Calls.clear();
      ForwardedVals.clear();
    }
  };

  DenseMap<BasicBlock *, BBCache> ExitCache;
  SmallVector<std::pair<MatchedLoadBarrier, PHINode *>, 16> DupToRemove;
  SmallVector<std::pair<CallInst *, CallInst *>, 16> DupCallsToReplace;

  SmallVector<DomTreeNode *, 32> Stack;
  if (DomTreeNode *Root = DT.getRootNode()) {
    Stack.push_back(Root);
  }

  while (!Stack.empty()) {
    DomTreeNode *Node = Stack.pop_back_val();
    BasicBlock *BB = Node->getBlock();

    BBCache Cache;
    if (DomTreeNode *IDomNode = Node->getIDom()) {
      BasicBlock *IDom = IDomNode->getBlock();
      if (BB->getSinglePredecessor() == IDom) {
        auto It = ExitCache.find(IDom);
        if (It != ExitCache.end()) Cache = It->second;
      } else {
        auto BIt = BarrierByMergeBB.find(BB);
        if (BIt != BarrierByMergeBB.end() && BIt->second.PredBB == IDom &&
            BB->hasNPredecessors(2)) {
          auto It = ExitCache.find(IDom);
          if (It != ExitCache.end()) Cache = It->second;
        }
      }
    }

    // Check if BB is the MergeBB of a surviving matched 2-pred load barrier.
    auto BIt = BarrierByMergeBB.find(BB);
    if (BIt != BarrierByMergeBB.end()) {
      MatchedLoadBarrier M = BIt->second;
      if (!Erased.count(M.CI) && M.MergeBB->hasNPredecessors(2)) {
        LBKeyTy Key(stripPureCastsAndZeroGEPs(M.Slot),
                    stripPureCastsAndZeroGEPs(M.OrigVal));
        auto CIt = Cache.Phis.find(Key);
        if (CIt != Cache.Phis.end() && CIt->second != M.MergePhi &&
            CIt->second->getType() == M.MergePhi->getType()) {
          DupToRemove.emplace_back(M, CIt->second);
          Erased.insert(M.CI);
        } else {
          Cache.Phis[Key] = M.MergePhi;
        }
      }
    }

    // Walk instructions in BB for direct call-level LB dedup and cache
    // invalidation on safepoints, atomics, or aliasing stores.
    for (Instruction &I : *BB) {
      if (auto *CI = dyn_cast<CallInst>(&I)) {
        if (const Function *Callee = CI->getCalledFunction()) {
          if (isLoadBarrierName(Callee->getName()) && !Erased.count(CI) &&
              CI->arg_size() >= 2) {
            Value *RawVal = stripPureCastsAndZeroGEPs(CI->getArgOperand(0));
            Value *RawSlot = stripPureCastsAndZeroGEPs(CI->getArgOperand(1));
            LBKeyTy Key(RawSlot, RawVal);

            // Chained barrier on an already-forwarded value in this
            // safepoint-free dominating region.
            auto FIt = Cache.ForwardedVals.find(RawVal);
            if (FIt != Cache.ForwardedVals.end() && FIt->second != CI &&
                FIt->second->getType() == CI->getType()) {
              DupCallsToReplace.emplace_back(CI, FIt->second);
              Erased.insert(CI);
              continue;
            }

            // Duplicate barrier on the same (strippedSlot, strippedVal).
            auto CIt = Cache.Calls.find(Key);
            if (CIt != Cache.Calls.end() && CIt->second != CI &&
                CIt->second->getType() == CI->getType()) {
              DupCallsToReplace.emplace_back(CI, CIt->second);
              Erased.insert(CI);
              continue;
            }

            Cache.Calls[Key] = CI;
            Cache.ForwardedVals[stripPureCastsAndZeroGEPs(CI)] = CI;
            continue;
          }
        }
      }

      if (isSafepointOrBarrier(I) || isa<AtomicCmpXchgInst>(&I) ||
          isa<AtomicRMWInst>(&I) ||
          (isa<CallBase>(&I) && I.mayWriteToMemory())) {
        Cache.clear();
        continue;
      }
      if (auto *SI = dyn_cast<StoreInst>(&I)) {
        // Card-table / cset-table stores cannot modify GC ref slots.
        if (isCardOrCsetTableStore(SI, DL)) {
          continue;
        }
        const Value *StoreBase = stripToBaseObject(SI->getPointerOperand());
        if (const auto *GV = dyn_cast<GlobalVariable>(StoreBase)) {
          if (GV->getName() == "scalanative_GC_helix_state") {
            Cache.clear();
            continue;
          }
        }
        if (!isa<AllocaInst>(StoreBase) && !isa<GlobalVariable>(StoreBase)) {
          Cache.clear();
        } else {
          // Retain Cache.ForwardedVals: stores to disjoint stack/global slots
          // cannot un-forward an SSA value already returned by a barrier.
          SmallVector<LBKeyTy, 4> PhiToDrop;
          for (auto &Entry : Cache.Phis) {
            if (!isDisjointFromStore(Entry.first.first, StoreBase)) {
              PhiToDrop.push_back(Entry.first);
            }
          }
          for (const LBKeyTy &K : PhiToDrop) {
            Cache.Phis.erase(K);
          }
          SmallVector<LBKeyTy, 4> CallToDrop;
          for (auto &Entry : Cache.Calls) {
            if (!isDisjointFromStore(Entry.first.first, StoreBase)) {
              CallToDrop.push_back(Entry.first);
            }
          }
          for (const LBKeyTy &K : CallToDrop) {
            Cache.Calls.erase(K);
          }
        }
        continue;
      }
    }

    ExitCache[BB] = std::move(Cache);

    for (DomTreeNode *Child : *Node) {
      Stack.push_back(Child);
    }
  }

  for (auto &Pair : DupToRemove) {
    removeLoadBarrierDiamond(Pair.first, Pair.second);
    Stats.LBElidedDup++;
    Changed++;
  }
  for (auto &Pair : DupCallsToReplace) {
    Pair.first->replaceAllUsesWith(Pair.second);
    Pair.first->eraseFromParent();
    Stats.LBElidedDup++;
    Changed++;
  }

  return Changed;
}

struct HelixOptimizerPass : public PassInfoMixin<HelixOptimizerPass> {
  PreservedAnalyses run(Module &M, ModuleAnalysisManager &MAM) {
    OptStats Stats;
    unsigned TotalChanged = 0;
    auto &FAM =
        MAM.getResult<FunctionAnalysisManagerModuleProxy>(M).getManager();

    SmallVector<Function *, 16> ChangedFns;
    for (Function &F : M) {
      if (F.isDeclaration()) continue;
      Stats.FunctionsVisited++;
      unsigned FnChanged = 0;

      DominatorTree &DT = FAM.getResult<DominatorTreeAnalysis>(F);
      LoopInfo &LI = FAM.getResult<LoopAnalysis>(F);
      FnChanged += hoistAndCseHelixStateLoads(F, DT, LI, Stats);
      FnChanged += pruneDeadRelocateChains(F, Stats);
      unsigned WBChanged = elideWriteBarriers(F, Stats);
      FnChanged += WBChanged;
      // Only recompute DT when elideWriteBarriers actually modified the CFG.
      if (WBChanged > 0) {
        FAM.invalidate(F, PreservedAnalyses::none());
      }
      DominatorTree &DT2 = FAM.getResult<DominatorTreeAnalysis>(F);
      FnChanged += elideLoadBarriers(F, DT2, Stats);

      if (FnChanged > 0) {
        ChangedFns.push_back(&F);
        TotalChanged += FnChanged;
      }
      if (verifyEnabled() && verifyFunction(F, &errs())) {
        errs() << "[HelixOptimizer VERIFY FAIL] fn=" << F.getName() << "\n";
      }
    }

    // Targeted lightweight cleanup on modified functions so folded branches,
    // dead PHIs, and erased barrier diamonds actually shrink code size.
    if (!ChangedFns.empty()) {
      FunctionPassManager CleanupFPM;
      CleanupFPM.addPass(SimplifyCFGPass());
      CleanupFPM.addPass(EarlyCSEPass());
      CleanupFPM.addPass(ADCEPass());
      for (Function *F : ChangedFns) {
        FAM.invalidate(*F, PreservedAnalyses::none());
        CleanupFPM.run(*F, FAM);
        if (verifyEnabled() && verifyFunction(*F, &errs())) {
          errs() << "[HelixOptimizer CLEANUP VERIFY FAIL] fn=" << F->getName()
                 << "\n";
        }
      }
    }

    if (statsEnabled()) {
      errs() << "[HelixOptimizer] module=" << M.getModuleIdentifier()
             << " fns=" << Stats.FunctionsVisited
             << " state_loads=" << Stats.StateLoadsSeen
             << " state_hoisted=" << Stats.StateLoadsHoisted
             << " state_cse=" << Stats.StateLoadsCSEd
             << " relocs=" << Stats.RelocsSeen
             << " dead_relocs_pruned=" << Stats.DeadRelocsPruned
             << " dead_gclive_nulled=" << Stats.DeadGCLiveNulled
             << " satb_total=" << Stats.SatbTotal
             << " satb_elided_fresh=" << Stats.SatbElidedFresh
             << " satb_elided_nonheap=" << Stats.SatbElidedNonHeap
             << " satb_skipped_atomic=" << Stats.SatbSkippedAtomic
             << " satb_skipped_safepoint=" << Stats.SatbSkippedSafepoint
             << " satb_skipped_prior_store=" << Stats.SatbSkippedPriorStore
             << " card_elided_null=" << Stats.CardElidedNull
             << " lb_total=" << Stats.LoadBarriersTotal
             << " lb_elided_nullcheck=" << Stats.LBElidedNullCheck
             << " lb_elided_dup=" << Stats.LBElidedDup
             << " lb_skipped_fwd_unsafe=" << Stats.LBSkippedFwdUnsafe << "\n";
    }
    return TotalChanged > 0 ? PreservedAnalyses::none()
                            : PreservedAnalyses::all();
  }
};

} // namespace

extern "C" LLVM_ATTRIBUTE_WEAK PassPluginLibraryInfo
llvmGetPassPluginInfo() {
  return {LLVM_PLUGIN_API_VERSION, "HelixOptimizer", LLVM_VERSION_STRING,
          [](PassBuilder &PB) {
            PB.registerOptimizerLastEPCallback(
#if LLVM_VERSION_MAJOR >= 20
                [](ModulePassManager &MPM, OptimizationLevel,
                   ThinOrFullLTOPhase Phase) {
                  if (Phase == ThinOrFullLTOPhase::ThinLTOPreLink ||
                      Phase == ThinOrFullLTOPhase::FullLTOPreLink) {
                    return;
                  }
                  MPM.addPass(HelixOptimizerPass());
                });
#else
                [](ModulePassManager &MPM, OptimizationLevel) {
                  MPM.addPass(HelixOptimizerPass());
                });
            PB.registerFullLinkTimeOptimizationLastEPCallback(
                [](ModulePassManager &MPM, OptimizationLevel) {
                  MPM.addPass(HelixOptimizerPass());
                });
#endif
          }};
}

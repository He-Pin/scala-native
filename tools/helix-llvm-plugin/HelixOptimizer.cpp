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
//   - Null-store card-barrier elision is a clean-room implementation of standard
//     generational GC invariants (no GPL OpenJDK/Graal source code copied).
//
// Phase 1 (verified on http4s_grpc_bench 0.bc/1.bc):
//   - Same-BB `@scalanative_GC_helix_state` same-field load CSE
//     (LLVM -O2 already saturates this: state_cse=0).
//   - Backward-reachability pruning of dead `gc.relocate` / `gc-live` chains
//     (zero dead chains emitted by HelixStatepointPlugin: dead_relocs_pruned=0).
//
// Phase 3 (clean-room; NO GPL OpenJDK/Graal source code copied):
//   - Verified from `HelixCollector.c`: Helix overwrites `obj->header` (word 0)
//     with the forwarding pointer during concurrent evacuation, so type/vtable/
//     offset-0 header reads MUST NOT skip the load barrier (`lb_skipped_fwd_unsafe`).
//   - Null-check-only load barrier elision (`lb_elided_nullcheck`): safe because
//     forwarding pointers are always non-null (`obj == null` iff forwarded == null).
//   - Duplicate same-BB load barrier elision (`lb_elided_dup`): when the exact
//     same `(slot, loaded_value)` passes through a second load barrier with zero
//     intervening safepoints, fences, atomics, or stores.
// Phase 2:
//   - Fresh-alloc SATB pre-write barrier elision (across cold diamond splits
//     `icmp ne i8, 0` + `!prof !2` calling `@scalanative_GC_helix_satb_barrier`).
//     Treats `invoke`, `gc.statepoint`, non-leaf `call`, `fence`, and inline
//     asm as terminating the fresh-alloc window. NEVER elides atomic CAS / RMW.
//   - Non-heap SATB barrier elision (`alloca` / constant `GlobalVariable`).
//   - Null-store post-write card-table mark elision (when storing `null` to a
//     ref slot; NEVER elides SATB pre-write barrier on null store).

#include "llvm/ADT/APInt.h"
#include "llvm/ADT/DenseMap.h"
#include "llvm/ADT/DenseSet.h"
#include "llvm/ADT/SmallVector.h"
#include "llvm/IR/BasicBlock.h"
#include "llvm/IR/CFG.h"
#include "llvm/IR/Constants.h"
#include "llvm/IR/DataLayout.h"
#include "llvm/IR/DerivedTypes.h"
#include "llvm/IR/Dominators.h"
#include "llvm/IR/Function.h"
#include "llvm/IR/Instructions.h"
#include "llvm/IR/IntrinsicInst.h"
#include "llvm/IR/Module.h"
#include "llvm/IR/Operator.h"
#include "llvm/IR/Statepoint.h"
#include "llvm/IR/Verifier.h"
#include "llvm/Passes/PassBuilder.h"
#include "llvm/Passes/PassPlugin.h"
#include "llvm/Support/raw_ostream.h"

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
  unsigned LBElidedMetadata = 0;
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
         Name == "scalanative_GC_alloc_small_zero" ||
         Name == "scalanative_GC_alloc_array" ||
         Name == "scalanative_GC_alloc" ||
         Name == "scalanative_GC_alloc_atomic";
}

// Return the Instruction defining the fresh GC allocation if V is directly
// returned by a Helix GC allocator (either pre-statepoint call or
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
    if (isa<InvokeInst>(CB)) return nullptr;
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

// Extract field index if Ptr is a constant-offset GEP off BaseObj.
// Returns true if we could extract a single concrete offset path; false if dynamic/unknown.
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
         Name == "scalanative_GC_helix_satb_barrier_wide";
}

static bool isLoadBarrierName(StringRef Name) {
  return Name == "scalanative_GC_helix_load_barrier" ||
         Name == "scalanative_GC_helix_load_barrier_wide";
}

// HelixBarrierState field layout (matches HelixBarriers.scala):
//   0: evacActive       (i8,  offset 0)
//   1: markingActive    (i8,  offset 1)
//   2: weakProcFlags    (i8,  offset 2)
//   3: regionShift      (i8,  offset 3)
//   4: heapBase         (i64, offset 8)
//   5: heapSize         (i64, offset 16)
//   6: heapDecodeBase   (i64, offset 24)
//   7: staticDecodeBase (i64, offset 32)
//   8: csetTable        (ptr, offset 40)
//   9: cardTable        (ptr, offset 48)
//  10: cardTableBias    (ptr, offset 56)
static constexpr int kHelixStateCardTableBiasIdx = 10;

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

static unsigned cseHelixStateLoads(Function &F, OptStats &Stats) {
  const DataLayout &DL = F.getParent()->getDataLayout();
  unsigned Removed = 0;
  for (BasicBlock &BB : F) {
    SmallDenseMap<std::pair<int, Type *>, LoadInst *, 8> Cached;
    SmallVector<LoadInst *, 8> ToErase;

    for (Instruction &I : BB) {
      if (isSafepointOrBarrier(I)) {
        Cached.clear();
        continue;
      }
      if (auto *SI = dyn_cast<StoreInst>(&I)) {
        const Value *Base = SI->getPointerOperand()->stripPointerCasts();
        if (getHelixStateField(Base, DL) >= 0 ||
            !isa<GetElementPtrInst>(SI->getPointerOperand()) ||
            !isa<PointerType>(Base->getType()) ||
            Base->getType()->getPointerAddressSpace() == 0) {
          Cached.clear();
        }
        continue;
      }
      if (auto *LI = dyn_cast<LoadInst>(&I)) {
        int Field = getHelixStateField(LI->getPointerOperand(), DL);
        if (Field < 0) continue;
        Stats.StateLoadsSeen++;
        if (LI->isVolatile()) continue;
        AtomicOrdering Ord = LI->getOrdering();
        if (Ord != AtomicOrdering::NotAtomic &&
            Ord != AtomicOrdering::Unordered &&
            Ord != AtomicOrdering::Monotonic) {
          continue;
        }
        auto Key = std::make_pair(Field, LI->getType());
        auto It = Cached.find(Key);
        if (It != Cached.end()) {
          LI->replaceAllUsesWith(It->second);
          ToErase.push_back(LI);
          Removed++;
        } else {
          Cached[Key] = LI;
        }
      }
    }

    for (LoadInst *LI : ToErase) {
      LI->eraseFromParent();
    }
  }
  Stats.StateLoadsCSEd += Removed;
  return Removed;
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

static void markBundleIdxLive(const GCStatepointInst *SP, unsigned Idx,
                              DenseSet<GCRelocateInst *> &LiveRelocs,
                              SmallVectorImpl<GCRelocateInst *> &Worklist) {
  auto Bundle = SP->getOperandBundle(LLVMContext::OB_gc_live);
  if (!Bundle.has_value()) return;
  if (Idx >= Bundle->Inputs.size()) return;
  Value *V = Bundle->Inputs[Idx].get();
  if (auto *PrevRI = dyn_cast<GCRelocateInst>(V)) {
    if (LiveRelocs.insert(PrevRI).second) {
      Worklist.push_back(PrevRI);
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

  DenseSet<GCRelocateInst *> LiveRelocs;
  SmallVector<GCRelocateInst *, 32> Worklist;
  for (GCRelocateInst *RI : AllRelocs) {
    bool HasRealUse = false;
    for (Use &U : RI->uses()) {
      if (!isGCLiveBundleUse(U)) {
        HasRealUse = true;
        break;
      }
    }
    if (HasRealUse && LiveRelocs.insert(RI).second) {
      Worklist.push_back(RI);
    }
  }

  while (!Worklist.empty()) {
    GCRelocateInst *RI = Worklist.pop_back_val();
    Value *Tok = RI->getOperand(0);
    unsigned BaseIdx = RI->getBasePtrIndex();
    unsigned DerIdx = RI->getDerivedPtrIndex();
    if (auto *SP = dyn_cast<GCStatepointInst>(Tok)) {
      markBundleIdxLive(SP, BaseIdx, LiveRelocs, Worklist);
      markBundleIdxLive(SP, DerIdx, LiveRelocs, Worklist);
    } else if (auto *LPI = dyn_cast<LandingPadInst>(Tok)) {
      BasicBlock *LPBB = LPI->getParent();
      for (BasicBlock *Pred : predecessors(LPBB)) {
        if (auto *InvSP = dyn_cast<GCStatepointInst>(Pred->getTerminator())) {
          markBundleIdxLive(InvSP, BaseIdx, LiveRelocs, Worklist);
          markBundleIdxLive(InvSP, DerIdx, LiveRelocs, Worklist);
        }
      }
    }
  }

  SmallVector<GCRelocateInst *, 32> DeadRelocs;
  DenseSet<Value *> DeadSet;
  for (GCRelocateInst *RI : AllRelocs) {
    if (!LiveRelocs.count(RI)) {
      DeadRelocs.push_back(RI);
      DeadSet.insert(RI);
    }
  }
  if (DeadRelocs.empty()) return 0;

  Type *PtrAS1 = PointerType::get(F.getContext(), 1);
  Constant *NullAS1 = ConstantPointerNull::get(cast<PointerType>(PtrAS1));
  for (GCStatepointInst *SP : AllSPs) {
    auto Bundle = SP->getOperandBundle(LLVMContext::OB_gc_live);
    if (!Bundle.has_value()) continue;
    unsigned StartIdx =
        SP->getBundleOperandsStartIndex() +
        static_cast<unsigned>(Bundle->Inputs.begin() -
                              SP->op_begin() -
                              SP->getBundleOperandsStartIndex());
    for (unsigned i = 0, e = Bundle->Inputs.size(); i < e; ++i) {
      Value *V = Bundle->Inputs[i].get();
      if (DeadSet.count(V) && V->getType() == PtrAS1) {
        SP->setOperand(StartIdx + i, NullAS1);
        Stats.DeadGCLiveNulled++;
      }
    }
  }

  unsigned Pruned = 0;
  for (GCRelocateInst *RI : DeadRelocs) {
    if (RI->use_empty()) {
      RI->eraseFromParent();
      Pruned++;
    }
  }
  Stats.DeadRelocsPruned += Pruned;
  return Pruned;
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

  // Walk backward from PredBB to AllocBB, allowing cold SATB diamond merges
  // as long as no safepoint / atomic / prior store to BaseObj occurred.
  for (unsigned Hop = 0; Hop < 8; ++Hop) {
    bool ReachedAlloc = (CurBB == AllocBB);
    auto It = CurBB->rbegin();
    auto End = CurBB->rend();
    for (; It != End; ++It) {
      const Instruction &I = *It;
      if (&I == AllocInst) {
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
        // Conservative: if a store touches the same BaseObj, allow only if
        // both resolve to non-overlapping constant byte offsets from BaseObj.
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
      // Conservatively block all other memory-writing instructions (including
      // llvm.memcpy/memmove/memset, scalanative_GC_helix_arraycopy_refs, and
      // any helper that may write to BaseObj).
      if (I.mayWriteToMemory()) {
        Stats.SatbSkippedPriorStore++;
        return false;
      }
    }
    if (ReachedAlloc) {
      return false;
    }

    // Step to unique predecessor, OR a simple diamond split where both
    // branches are safepoint-free SATB cold blocks converging at CurBB.
    if (const BasicBlock *UP = CurBB->getUniquePredecessor()) {
      CurBB = UP;
      continue;
    }
    // Check 2-predecessor diamond: P -> CurBB and P -> Cold -> CurBB
    SmallVector<const BasicBlock *, 4> Preds(predecessors(CurBB));
    if (Preds.size() == 2) {
      const BasicBlock *A = Preds[0];
      const BasicBlock *B = Preds[1];
      auto isColdSatbHop = [&](const BasicBlock *Mid, const BasicBlock *Entry) {
        if (Mid->getSinglePredecessor() != Entry) return false;
        if (Mid->size() != 2) return false;
        const auto *CI = dyn_cast<CallInst>(&Mid->front());
        if (!CI) return false;
        const Function *Callee = CI->getCalledFunction();
        if (!Callee || !isSatbBarrierName(Callee->getName())) {
          return false;
        }
        const auto *BI = dyn_cast<BranchInst>(Mid->getTerminator());
        return BI && BI->isUnconditional() && BI->getSuccessor(0) == CurBB;
      };
      if (isColdSatbHop(A, B)) {
        CurBB = B;
        continue;
      }
      if (isColdSatbHop(B, A)) {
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

    // Must be the sole instruction (plus unconditional branch) in a single-pred cold block.
    BasicBlock *PredBB = ColdBB->getSinglePredecessor();
    if (!PredBB) continue;
    if (ColdBB->size() != 2) continue;
    auto *ColdBr = dyn_cast<BranchInst>(ColdBB->getTerminator());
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
    CI->eraseFromParent();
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
              // Verify this store writes to `helix_state[10][ptrtoint(slot) >> 9]`.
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
  AddrSpaceCastInst *Cast = nullptr;
  BasicBlock *PredBB = nullptr;
  BasicBlock *ColdBB = nullptr;
  BasicBlock *MergeBB = nullptr;
  BranchInst *PredBr = nullptr;
  PHINode *MergePhi = nullptr;
  Value *OrigVal = nullptr;
  Value *Slot = nullptr;
};

static bool matchLoadBarrierDiamond(CallInst *CI, MatchedLoadBarrier &M) {
  if (CI->getNumOperands() < 2) return false;
  BasicBlock *ColdBB = CI->getParent();
  BasicBlock *PredBB = ColdBB->getSinglePredecessor();
  if (!PredBB) return false;
  // Allow LLVM-O2-sunk pure address computations (`gep`/`addrspacecast`/`bitcast`)
  // before CI inside the single-predecessor cold block.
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
  auto *Cast = dyn_cast<AddrSpaceCastInst>(&*It);
  if (!Cast || Cast->getPointerOperand() != CI) return false;
  ++It;
  auto *ColdBr = dyn_cast<BranchInst>(&*It);
  if (!ColdBr || !ColdBr->isUnconditional()) return false;
  BasicBlock *MergeBB = ColdBr->getSuccessor(0);

  auto *PredBr = dyn_cast<BranchInst>(PredBB->getTerminator());
  if (!PredBr || !PredBr->isConditional()) return false;
  bool TrueIsCold = (PredBr->getSuccessor(0) == ColdBB &&
                     PredBr->getSuccessor(1) == MergeBB);
  bool FalseIsCold = (PredBr->getSuccessor(1) == ColdBB &&
                      PredBr->getSuccessor(0) == MergeBB);
  if (!TrueIsCold && !FalseIsCold) return false;

  if (!Cast->hasOneUse()) return false;
  auto *MergePhi = dyn_cast<PHINode>(*Cast->user_begin());
  if (!MergePhi || MergePhi->getParent() != MergeBB) return false;
  int PredIdx = MergePhi->getBasicBlockIndex(PredBB);
  int ColdIdx = MergePhi->getBasicBlockIndex(ColdBB);
  if (PredIdx < 0 || ColdIdx < 0) return false;
  if (MergePhi->getIncomingValue(ColdIdx) != Cast) return false;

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
  // Drop references and remove all ColdBB instructions (including O2-sunk GEPs/casts)
  // before erasing the block itself.
  M.ColdBB->dropAllReferences();
  while (!M.ColdBB->empty()) {
    M.ColdBB->back().eraseFromParent();
  }
  M.ColdBB->eraseFromParent();

  // If MergePhi now only has PredBB (single incoming value), fold it cleanly.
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

static unsigned elideLoadBarriers(Function &F, OptStats &Stats) {
  unsigned Changed = 0;

  // Collect all load barrier calls in function order.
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

  // 1. Null-check-only load-barrier elision (and explicitly track header/fwd-unsafe skips).
  DenseSet<CallInst *> Erased;
  SmallVector<MatchedLoadBarrier, 32> Surviving;
  for (CallInst *CI : LBCalls) {
    MatchedLoadBarrier M;
    if (!matchLoadBarrierDiamond(CI, M)) continue;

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
    Surviving.push_back(M);
  }

  // 2. Duplicate load-barrier elision on the exact same (Slot, OrigVal) when
  //    separated by zero safepoints, fences, atomics, or stores (same BB chain
  //    through MergeBB -> next PredBB).
  for (size_t i = 0; i < Surviving.size(); ++i) {
    MatchedLoadBarrier &First = Surviving[i];
    if (Erased.count(First.CI)) continue;
    BasicBlock *CurMerge = First.MergeBB;
    if (!CurMerge->getUniquePredecessor() &&
        !CurMerge->hasNPredecessors(2)) {
      continue;
    }
    for (size_t j = i + 1; j < Surviving.size(); ++j) {
      MatchedLoadBarrier &Second = Surviving[j];
      if (Erased.count(Second.CI)) continue;
      if (Second.PredBB != CurMerge) continue;
      if (Second.Slot != First.Slot || Second.OrigVal != First.OrigVal) continue;

      bool Safe = true;
      for (const Instruction &I : *CurMerge) {
        if (&I == Second.PredBr) break;
        if (isa<StoreInst>(&I) || isa<AtomicCmpXchgInst>(&I) ||
            isa<AtomicRMWInst>(&I) || isSafepointOrBarrier(I)) {
          Safe = false;
          break;
        }
      }
      if (!Safe) continue;

      removeLoadBarrierDiamond(Second, First.MergePhi);
      Erased.insert(Second.CI);
      Stats.LBElidedDup++;
      Changed++;
      break;
    }
  }

  return Changed;
}

struct HelixOptimizerPass : public PassInfoMixin<HelixOptimizerPass> {
  PreservedAnalyses run(Module &M, ModuleAnalysisManager &) {
    OptStats Stats;
    unsigned Changed = 0;
    for (Function &F : M) {
      if (F.isDeclaration()) continue;
      Stats.FunctionsVisited++;
      Changed += cseHelixStateLoads(F, Stats);
      Changed += pruneDeadRelocateChains(F, Stats);
      Changed += elideWriteBarriers(F, Stats);
      Changed += elideLoadBarriers(F, Stats);
      if (verifyEnabled() && verifyFunction(F, &errs())) {
        errs() << "[HelixOptimizer VERIFY FAIL] fn=" << F.getName() << "\n";
      }
    }
    if (statsEnabled()) {
      errs() << "[HelixOptimizer] module=" << M.getModuleIdentifier()
             << " fns=" << Stats.FunctionsVisited
             << " state_loads=" << Stats.StateLoadsSeen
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
             << " lb_elided_metadata=" << Stats.LBElidedMetadata
             << " lb_elided_dup=" << Stats.LBElidedDup
             << " lb_skipped_fwd_unsafe=" << Stats.LBSkippedFwdUnsafe << "\n";
    }
    return Changed > 0 ? PreservedAnalyses::none() : PreservedAnalyses::all();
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

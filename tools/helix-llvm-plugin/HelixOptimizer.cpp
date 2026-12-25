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
#include "llvm/ADT/PostOrderIterator.h"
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
#include "llvm/IR/InlineAsm.h"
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
  // Counts erased load instances replaced by a hoisted load (matching Phase 1).
  unsigned StateLoadsHoisted = 0;
  unsigned StateLoadsCSEd = 0;
  unsigned StateLoadsCSEdMerge = 0;
  unsigned RelocsSeen = 0;
  unsigned DeadRelocsPruned = 0;
  unsigned DeadGCLiveNulled = 0;
  unsigned SatbTotal = 0;
  unsigned SatbElidedFresh = 0;
  unsigned SatbElidedNonHeap = 0;
  unsigned SatbSkippedAtomic = 0;
  unsigned SatbSkippedSafepoint = 0;
  unsigned SatbSkippedPriorStore = 0;
  unsigned SatbElidedDirect = 0;
  unsigned CardElidedNull = 0;
  unsigned CardElidedFastNull = 0;
  unsigned CardElidedFresh = 0;
  unsigned CardElidedNonHeap = 0;
  unsigned AttrsApplied = 0;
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

// Conservative floor across all targets: `HELIX_MIN_REGION_SHIFT` is 14
// (16 KiB micro-regions) on 32-bit/NO_MMU/EMBEDDED/PLAYDATE targets and 17
// (128 KiB) on 64-bit targets, so sizes > 8 KiB may route to large/non-young
// regions.
static constexpr uint64_t kHelixMinRegionSizeHalf = (1ULL << 14) / 2;

static bool isYoungOnlyAllocFunctionName(StringRef Name) {
  return Name == "scalanative_GC_alloc_small";
}

// Require explicit `!helix.non_pinned_alloc` metadata emitted by codegen on
// provably non-intrinsic-pinned `scalanative_GC_alloc_small` calls. Without
// this metadata, bail out conservatively because `HelixHeap_AllocSmall` routes
// intrinsic-pinned RTTIs (e.g. conservative `BlobArray`) to pinned/non-young
// regions.
static bool isProvablyNonPinnedRtti(const Instruction *AllocCall,
                                    const Value * /*Rtti*/) {
  return AllocCall &&
         AllocCall->getMetadata("helix.non_pinned_alloc") != nullptr;
}

static bool isNonHeapTarget(const Value *BaseObj) {
  if (!BaseObj) return false;
  if (isa<AllocaInst>(BaseObj)) return true;
  if (const auto *GV = dyn_cast<GlobalVariable>(BaseObj)) {
    return GV->isConstant();
  }
  return false;
}

static bool isCardBarrierName(StringRef Name) {
  return Name == "scalanative_GC_helix_card_fast";
}

// Proven non-freeing void slow-path helpers (no malloc/free/workqueue push).
static bool isNoFreeVoidBarrierSlowPath(StringRef Name) {
  return Name == "scalanative_GC_helix_card_fast" ||
         Name == "scalanative_GC_helix_pin";
}

// Void SATB slow paths: may transitively reach `HelixWorkQueue_PushItems`
// (`malloc`/`free`), so they must NOT receive `nofree`.
static bool isSatbVoidBarrierSlowPath(StringRef Name) {
  return Name == "scalanative_GC_helix_satb_barrier" ||
         Name == "scalanative_GC_helix_satb_fast" ||
         Name == "scalanative_GC_helix_satb_barrier_wide" ||
         Name == "scalanative_GC_helix_satb_wide_fast";
}

// Read-barrier slow paths: may transitively reach `HelixWorkQueue_PushItems`,
// so they must NOT receive `nofree`.
static bool isLvbBarrierSlowPath(StringRef Name) {
  return Name == "scalanative_GC_helix_load_barrier" ||
         Name == "scalanative_GC_helix_load_barrier_fast" ||
         Name == "scalanative_GC_helix_load_barrier_wide" ||
         Name == "scalanative_GC_helix_load_barrier_wide_fast";
}

// Proven non-freeing leaf barrier helper.
static bool isNoFreeLeafBarrierHelper(StringRef Name) {
  return Name == "scalanative_GC_helix_weak_ref_refers_to";
}

// Other leaf barrier helpers that may allocate/free workqueue chunks.
// NOTE: `scalanative_GC_helix_arraycopy_refs` calls `scalanative_GC_yield()`
// and MUST NOT be listed here or marked `gc-leaf-function`.
static bool isLeafBarrierHelperMayFree(StringRef Name) {
  return Name == "scalanative_GC_helix_satb_keep_alive" ||
         Name == "scalanative_GC_helix_weak_ref_get" ||
         Name == "scalanative_GC_helix_identity_hash_code" ||
         Name == "scalanative_GC_helix_clone_barrier";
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

static bool isYoungOnlyFreshAllocInst(const Instruction *AllocInst) {
  if (!AllocInst) return false;
  const Function *Callee = nullptr;
  const Value *RttiArg = nullptr;
  const Value *SizeArg = nullptr;
  const Instruction *CallSite = nullptr;

  if (const auto *II = dyn_cast<IntrinsicInst>(AllocInst)) {
    if (II->getIntrinsicID() == Intrinsic::experimental_gc_result) {
      if (const auto *SP = dyn_cast<GCStatepointInst>(II->getArgOperand(0))) {
        CallSite = SP;
        Callee = SP->getActualCalledFunction();
        if (SP->actual_arg_size() >= 2) {
          auto ArgIt = SP->actual_arg_begin();
          RttiArg = ArgIt->get();
          SizeArg = (ArgIt + 1)->get();
        }
      }
    }
  } else if (const auto *CB = dyn_cast<CallBase>(AllocInst)) {
    CallSite = CB;
    Callee = CB->getCalledFunction();
    if (CB->arg_size() >= 2) {
      RttiArg = CB->getArgOperand(0);
      SizeArg = CB->getArgOperand(1);
    }
  }

  if (!Callee || !isYoungOnlyAllocFunctionName(Callee->getName())) return false;
  const auto *SizeCI = dyn_cast_or_null<ConstantInt>(SizeArg);
  if (!SizeCI || SizeCI->isZero() || SizeCI->getZExtValue() > kHelixMinRegionSizeHalf) return false;
  return isProvablyNonPinnedRtti(CallSite, RttiArg);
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

// Return true if CB is Helix's zero-instruction register-pinning inline asm
// (`asm sideeffect "", "=r,0"(%x)` with `gc-leaf-function` and
// `memory(inaccessiblemem: readwrite)`). Within a safepoint-free dominating
// region it is an identity pass-through that cannot touch heap memory,
// reference slots, or GC state.
static bool isNoopPinRefRegAsm(const CallBase *CB) {
  if (!CB) return false;
  const auto *IA = dyn_cast<InlineAsm>(CB->getCalledOperand());
  if (!IA) return false;
  if (!IA->getAsmString().empty() || IA->getConstraintString() != "=r,0" ||
      IA->isAlignStack()) {
    return false;
  }
  if (CB->hasOperandBundles() || !CB->doesNotThrow() || CB->isConvergent() ||
      !CB->getType()->isPointerTy() || CB->arg_size() != 1 ||
      CB->getType() != CB->getArgOperand(0)->getType()) {
    return false;
  }
  return CB->hasFnAttr("gc-leaf-function") &&
         CB->onlyAccessesInaccessibleMemory();
}

// Strip pointer casts, all-zero-index GEPs, and zero-instruction
// `GCHelixPinRefReg` inline asm wrappers to normalize operands within a
// safepoint-free region.
static const Value *stripCastsZeroGEPsAndPin(const Value *V) {
  SmallPtrSet<const Value *, 8> Visited;
  while (V && Visited.insert(V).second) {
    if (const auto *ASC = dyn_cast<AddrSpaceCastOperator>(V)) {
      V = ASC->getPointerOperand();
      continue;
    }
    if (const auto *BC = dyn_cast<BitCastOperator>(V)) {
      V = BC->getOperand(0);
      continue;
    }
    if (const auto *GEP = dyn_cast<GEPOperator>(V)) {
      if (GEP->hasAllZeroIndices()) {
        V = GEP->getPointerOperand();
        continue;
      }
    }
    if (const auto *CB = dyn_cast<CallBase>(V)) {
      if (isNoopPinRefRegAsm(CB)) {
        V = CB->getArgOperand(0);
        continue;
      }
    }
    break;
  }
  return V;
}

static Value *stripCastsZeroGEPsAndPin(Value *V) {
  return const_cast<Value *>(
      stripCastsZeroGEPsAndPin(static_cast<const Value *>(V)));
}

// Strip addrspacecast / bitcast / GEP and zero-instruction pin inline asm to
// locate the underlying object base inside a safepoint-free region.
static const Value *stripToBaseObjectWithPin(const Value *Ptr) {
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
    if (const auto *CB = dyn_cast<CallBase>(Ptr)) {
      if (isNoopPinRefRegAsm(CB)) {
        Ptr = CB->getArgOperand(0);
        continue;
      }
    }
    break;
  }
  return Ptr;
}

static bool sameBaseObjectWithPin(const Value *A, const Value *B) {
  if (!A || !B) return false;
  return stripToBaseObjectWithPin(A) == stripToBaseObjectWithPin(B);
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

static bool isSyncBoundaryStore(const StoreInst *SI) {
  if (SI->isVolatile()) return true;
  AtomicOrdering Ord = SI->getOrdering();
  return Ord == AtomicOrdering::Release ||
         Ord == AtomicOrdering::AcquireRelease ||
         Ord == AtomicOrdering::SequentiallyConsistent;
}

static bool isCardOrCsetTableStore(const StoreInst *SI, const DataLayout &DL) {
  if (isSyncBoundaryStore(SI)) return false;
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

static bool isSyncBoundaryLoad(const LoadInst *LI) {
  if (LI->isVolatile()) return true;
  AtomicOrdering Ord = LI->getOrdering();
  return Ord == AtomicOrdering::Acquire ||
         Ord == AtomicOrdering::AcquireRelease ||
         Ord == AtomicOrdering::SequentiallyConsistent;
}

// Only `scalanative_GC_helix_card_fast` is both read-only on
// `@scalanative_GC_helix_state` and genuinely sync-free (a single relaxed
// store to `cardTable[cardIdx]`). `load_barrier*` and `satb_*` perform
// real synchronization (locks / RMWs / CAS / acquire loads) and MUST
// invalidate `MutCache`.
static bool isStateReadOnlyBarrierCall(const CallBase *CB) {
  if (CB->isInlineAsm()) return false;
  if (const Function *Callee = CB->getCalledFunction()) {
    return isCardBarrierName(Callee->getName());
  }
  return false;
}

static bool isEligibleStateLoad(const LoadInst *LI) {
  return !isSyncBoundaryLoad(LI);
}

// Fields 3..8 (`regionShift`, `heapBase`, `heapSize`, `heapDecodeBase`,
// `staticDecodeBase`, `csetTable`) are initialized once during startup
// (`HelixBarrier_Init` / `scalanative_GC_*init*`) before mutator threads run
// and remain immutable thereafter. Bail out if this function directly writes
// any of those fields, performs a non-constant-offset store to StateGV, uses
// cmpxchg/atomicrmw or mem intrinsics targeting StateGV, or calls GC init.
static bool isStateGVPointer(const Value *Ptr, const DataLayout & /*DL*/) {
  if (!Ptr || !Ptr->getType()->isPointerTy()) return false;
  SmallVector<const Value *, 16> Worklist;
  SmallPtrSet<const Value *, 16> Visited;
  Worklist.push_back(Ptr);
  Visited.insert(Ptr);
  unsigned Steps = 0;
  constexpr unsigned kMaxNodes = 64;

  while (!Worklist.empty()) {
    if (Steps++ >= kMaxNodes) {
      // Conservative bail-out if the pointer graph exceeds our bound.
      return true;
    }
    const Value *Cur = Worklist.pop_back_val();
    if (!Cur) continue;
    if (const auto *GV = dyn_cast<GlobalVariable>(Cur)) {
      if (GV->getName() == "scalanative_GC_helix_state") return true;
      continue;
    }
    auto push = [&](const Value *V) {
      if (V && !isa<ConstantPointerNull>(V) && Visited.insert(V).second) {
        Worklist.push_back(V);
      }
    };
    if (const auto *GA = dyn_cast<GlobalAlias>(Cur)) {
      push(GA->getAliasee());
    } else if (const auto *ASC = dyn_cast<AddrSpaceCastOperator>(Cur)) {
      push(ASC->getPointerOperand());
    } else if (const auto *BC = dyn_cast<BitCastOperator>(Cur)) {
      push(BC->getOperand(0));
    } else if (const auto *GEP = dyn_cast<GEPOperator>(Cur)) {
      push(GEP->getPointerOperand());
    } else if (const auto *CB = dyn_cast<CallBase>(Cur)) {
      if (isNoopPinRefRegAsm(CB)) {
        push(CB->getArgOperand(0));
      }
    } else if (const auto *PN = dyn_cast<PHINode>(Cur)) {
      for (const Value *In : PN->incoming_values()) {
        push(In);
      }
    } else if (const auto *Sel = dyn_cast<SelectInst>(Cur)) {
      push(Sel->getTrueValue());
      push(Sel->getFalseValue());
    } else if (const auto *FI = dyn_cast<FreezeInst>(Cur)) {
      push(FI->getOperand(0));
    } else if (const auto *ITP = dyn_cast<IntToPtrInst>(Cur)) {
      push(ITP->getOperand(0));
    } else if (const auto *PTI = dyn_cast<PtrToIntOperator>(Cur)) {
      push(PTI->getPointerOperand());
    }
  }
  return false;
}

static bool funcMayWriteImmutableState(const Function &F,
                                       const DataLayout &DL) {
  const GlobalVariable *StateGV =
      F.getParent()->getGlobalVariable("scalanative_GC_helix_state");
  const uint64_t ImmStart = getHelixStateFieldByteOffset(3, StateGV, DL);
  auto mayWriteImmPtr = [&](const Value *Ptr, Type *WrittenTy) -> bool {
    int Field = getHelixStateField(Ptr, DL);
    if (isImmutableHelixStateField(Field)) return true;
    if (Field >= 0 && Field <= 2) {
      TypeSize StoreSize = DL.getTypeStoreSize(WrittenTy);
      if (StoreSize.isScalable()) return true;
      uint64_t WriteStart = getHelixStateFieldByteOffset(Field, StateGV, DL);
      uint64_t WriteBytes = StoreSize.getFixedValue();
      if (WriteStart < ImmStart && WriteBytes > ImmStart - WriteStart) {
        return true;
      }
      return false;
    }
    if (Field >= 9) return false;
    // Unknown / non-constant offset or select/phi/alias into StateGV.
    return isStateGVPointer(Ptr, DL);
  };
  for (const BasicBlock &BB : F) {
    for (const Instruction &I : BB) {
      if (const auto *SI = dyn_cast<StoreInst>(&I)) {
        if (mayWriteImmPtr(SI->getPointerOperand(),
                           SI->getValueOperand()->getType())) {
          return true;
        }
      } else if (const auto *CX = dyn_cast<AtomicCmpXchgInst>(&I)) {
        if (mayWriteImmPtr(CX->getPointerOperand(),
                           CX->getNewValOperand()->getType())) {
          return true;
        }
      } else if (const auto *RMW = dyn_cast<AtomicRMWInst>(&I)) {
        if (mayWriteImmPtr(RMW->getPointerOperand(),
                           RMW->getValOperand()->getType())) {
          return true;
        }
      } else if (const auto *MI = dyn_cast<MemIntrinsic>(&I)) {
        if (isStateGVPointer(MI->getRawDest(), DL)) return true;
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

  using KeyTy = std::tuple<int, Type *, unsigned, unsigned>;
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
      KeyTy Key(Field, Ld->getType(), static_cast<unsigned>(Ld->getOrdering()),
                static_cast<unsigned>(Ld->getSyncScopeID()));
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

  // Phase 1.5: Hoist duplicate startup-immutable state loads (fields 3..8)
  // that live in non-dominating sibling blocks (e.g. if/else or switch arms)
  // to their nearest common dominator (NCD). If the NCD already contains an
  // eligible load for that key, skip insertion and let Phase 2 CSE reuse it.
  if (AllowImmutableOpt && StateGV) {
    DenseMap<KeyTy, SmallVector<std::pair<LoadInst *, int>, 4>> ImmByKey;
    for (BasicBlock &BB : F) {
      if (!DT.isReachableFromEntry(&BB)) continue;
      for (Instruction &I : BB) {
        auto *Ld = dyn_cast<LoadInst>(&I);
        if (!Ld || !isEligibleStateLoad(Ld) || SynthesizedLoads.count(Ld)) {
          continue;
        }
        int Field = getHelixStateField(Ld->getPointerOperand(), DL);
        if (!isImmutableHelixStateField(Field)) continue;
        KeyTy Key(Field, Ld->getType(), static_cast<unsigned>(Ld->getOrdering()),
                static_cast<unsigned>(Ld->getSyncScopeID()));
        ImmByKey[Key].emplace_back(Ld, Field);
      }
    }

    for (auto &KV : ImmByKey) {
      const KeyTy &Key = KV.first;
      auto &Loads = KV.second;
      if (Loads.size() < 2) continue;

      SyncScope::ID FirstScope = Loads[0].first->getSyncScopeID();

      BasicBlock *NCD = Loads[0].first->getParent();
      for (size_t i = 1; i < Loads.size() && NCD; ++i) {
        NCD = DT.findNearestCommonDominator(NCD, Loads[i].first->getParent());
      }
      if (!NCD || isa<CatchSwitchInst>(NCD->getTerminator())) continue;

      // If NCD already contains one of these loads, Phase 2 RPO CSE handles it.
      bool NCDHasLoad = false;
      for (auto &Entry : Loads) {
        if (Entry.first->getParent() == NCD) {
          NCDHasLoad = true;
          break;
        }
      }
      if (NCDHasLoad) continue;

      // Check if we can also hoist further to an enclosing loop preheader.
      if (Loop *L = LI.getLoopFor(NCD)) {
        Loop *Outer = L;
        BasicBlock *BestPH = nullptr;
        while (Outer) {
          BasicBlock *PH = Outer->getLoopPreheader();
          if (PH && !isa<CatchSwitchInst>(PH->getTerminator())) {
            BestPH = PH;
            Outer = Outer->getParentLoop();
          } else {
            break;
          }
        }
        if (BestPH) {
          NCD = BestPH;
        }
      }

      Align MinAlign = Loads[0].first->getAlign();
      for (size_t i = 1; i < Loads.size(); ++i) {
        MinAlign = std::min(MinAlign, Loads[i].first->getAlign());
      }

      int Field = std::get<0>(Key);
      IRBuilder<> Builder(NCD->getTerminator());
      uint64_t ByteOff = getHelixStateFieldByteOffset(Field, StateGV, DL);
      Value *Ptr = StateGV;
      if (ByteOff != 0) {
        Ptr = Builder.CreateInBoundsGEP(Builder.getInt8Ty(), StateGV,
                                        Builder.getInt64(ByteOff),
                                        "helix.state.ptr");
      }
      LoadInst *HoistedLd =
          Builder.CreateLoad(std::get<1>(Key), Ptr, Loads[0].first->getName());
      HoistedLd->setAlignment(MinAlign);
      if (Loads[0].first->isAtomic()) {
        HoistedLd->setAtomic(Loads[0].first->getOrdering(), FirstScope);
      }
      // Do not attach !invariant.load / !range / !tbaa to speculatively
      // hoisted Phase 1.5 loads because execution is not guaranteed on all
      // paths out of NCD.
      SynthesizedLoads.insert(HoistedLd);

      for (auto &Entry : Loads) {
        LoadInst *Ld = Entry.first;
        Stats.StateLoadsSeen++;
        Ld->replaceAllUsesWith(HoistedLd);
        Ld->eraseFromParent();
        Hoisted++;
      }
    }
  }

  // Phase 2: Cross-BB Reverse Post-Order CSE.
  //   - Immutable fields (3..8): inherited unconditionally from IDom.
  //   - Mutable fields (0, 1, 2, 9, 10):
  //       * Single-predecessor BB inherits ExitMutable[Pred].
  //       * Acyclic multi-predecessor merge (<= 8 preds, all already visited)
  //         inherits the exact intersection of ExitMutable[P] across every
  //         predecessor where the mapped LoadInst* matches identically and
  //         strictly dominates BB.
  //       * Loop headers (unvisited backedge pred) conservatively start empty.
  //   - Volatile loads/stores, Acquire+ loads, Release+ stores, fences,
  //     invokes, statepoints, inline asm, atomics, state-aliasing stores,
  //     and non-barrier memory-writing calls invalidate MutCache.
  unsigned CSEdMerge = 0;
  using CacheTy = SmallDenseMap<KeyTy, LoadInst *, 8>;

  DenseMap<BasicBlock *, CacheTy> ExitImmutable;
  DenseMap<BasicBlock *, CacheTy> ExitMutable;
  SmallVector<LoadInst *, 16> ToErase;

  ReversePostOrderTraversal<Function *> RPOT(&F);
  for (BasicBlock *BB : RPOT) {
    CacheTy ImmCache;
    CacheTy MutCache;
    bool FromMultiPredMerge = false;

    if (DomTreeNode *Node = DT.getNode(BB)) {
      if (DomTreeNode *IDomNode = Node->getIDom()) {
        BasicBlock *IDom = IDomNode->getBlock();
        if (AllowImmutableOpt) {
          auto It = ExitImmutable.find(IDom);
          if (It != ExitImmutable.end()) ImmCache = It->second;
        }
      }
    }

    if (BasicBlock *SinglePred = BB->getUniquePredecessor()) {
      auto It = ExitMutable.find(SinglePred);
      if (It != ExitMutable.end()) {
        MutCache = It->second;
      }
    } else {
      SmallVector<BasicBlock *, 8> Preds(predecessors(BB));
      if (Preds.size() >= 2 && Preds.size() <= 8) {
        bool AllVisited = true;
        for (BasicBlock *P : Preds) {
          if (ExitMutable.find(P) == ExitMutable.end()) {
            AllVisited = false;
            break;
          }
        }
        if (AllVisited) {
          const CacheTy &First = ExitMutable[Preds[0]];
          for (const auto &Entry : First) {
            bool SameInAll = true;
            for (size_t i = 1; i < Preds.size(); ++i) {
              const CacheTy &Other = ExitMutable[Preds[i]];
              auto OIt = Other.find(Entry.first);
              if (OIt == Other.end() || OIt->second != Entry.second) {
                SameInAll = false;
                break;
              }
            }
            if (SameInAll && DT.dominates(Entry.second->getParent(), BB)) {
              MutCache[Entry.first] = Entry.second;
            }
          }
          FromMultiPredMerge = !MutCache.empty();
        }
      }
    }

    for (Instruction &I : *BB) {
      if (auto *CB = dyn_cast<CallBase>(&I)) {
        if (isNoopPinRefRegAsm(CB)) {
          continue;
        }
        if (isSafepointOrBarrier(I) ||
            (I.mayWriteToMemory() && !isStateReadOnlyBarrierCall(CB))) {
          MutCache.clear();
          FromMultiPredMerge = false;
          continue;
        }
        continue;
      }
      if (isSafepointOrBarrier(I) || isa<AtomicCmpXchgInst>(&I) ||
          isa<AtomicRMWInst>(&I)) {
        MutCache.clear();
        FromMultiPredMerge = false;
        continue;
      }
      if (auto *SI = dyn_cast<StoreInst>(&I)) {
        if (isSyncBoundaryStore(SI) || storeMayAliasHelixState(SI, DL)) {
          MutCache.clear();
          FromMultiPredMerge = false;
        }
        continue;
      }
      if (auto *Ld = dyn_cast<LoadInst>(&I)) {
        if (isSyncBoundaryLoad(Ld)) {
          MutCache.clear();
          FromMultiPredMerge = false;
        }
        int Field = getHelixStateField(Ld->getPointerOperand(), DL);
        if (Field < 0) continue;
        if (!SynthesizedLoads.count(Ld)) {
          Stats.StateLoadsSeen++;
        }
        if (!isEligibleStateLoad(Ld)) continue;

        KeyTy Key(Field, Ld->getType(), static_cast<unsigned>(Ld->getOrdering()),
                static_cast<unsigned>(Ld->getSyncScopeID()));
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
            if (FromMultiPredMerge && It->second->getParent() != BB) {
              CSEdMerge++;
            }
          } else {
            MutCache[Key] = Ld;
          }
        }
      }
    }

    ExitImmutable[BB] = std::move(ImmCache);
    ExitMutable[BB] = std::move(MutCache);
  }

  for (LoadInst *Ld : ToErase) {
    Ld->eraseFromParent();
  }

  Stats.StateLoadsHoisted += Hoisted;
  Stats.StateLoadsCSEd += CSEd;
  Stats.StateLoadsCSEdMerge += CSEdMerge;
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
          sameBaseObjectWithPin(CX->getPointerOperand(), Slot)) {
        return true;
      }
    } else if (const auto *RMW = dyn_cast<AtomicRMWInst>(&I)) {
      if (RMW->getPointerOperand() == Slot ||
          sameBaseObjectWithPin(RMW->getPointerOperand(), Slot)) {
        return true;
      }
    } else if (const auto *CB = dyn_cast<CallBase>(&I)) {
      if (isNoopPinRefRegAsm(CB)) {
        continue;
      }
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

// Conservatively return true if `V` can originate from `BaseObj` through
// casts, GEPs, `ptrtoint`/`inttoptr`, `select`, `phi`, aggregate
// insert/extract, or integer arithmetic.
static bool valueMayDeriveFromBase(const Value *V, const Value *BaseObj) {
  if (!V || !BaseObj) return false;
  SmallVector<const Value *, 16> Worklist;
  SmallPtrSet<const Value *, 32> Visited;
  Worklist.push_back(V);
  Visited.insert(V);
  unsigned Steps = 0;

  while (!Worklist.empty() && Steps++ < 32) {
    const Value *Cur = Worklist.pop_back_val();
    if (Cur == BaseObj) return true;
    auto push = [&](const Value *Op) {
      if (Op && !isa<Constant>(Op) && Visited.insert(Op).second) {
        Worklist.push_back(Op);
      }
    };
    if (const auto *ASC = dyn_cast<AddrSpaceCastOperator>(Cur)) {
      push(ASC->getPointerOperand());
    } else if (const auto *BC = dyn_cast<BitCastOperator>(Cur)) {
      push(BC->getOperand(0));
    } else if (const auto *GEP = dyn_cast<GEPOperator>(Cur)) {
      push(GEP->getPointerOperand());
    } else if (const auto *PTI = dyn_cast<PtrToIntOperator>(Cur)) {
      push(PTI->getPointerOperand());
    } else if (const auto *ITP = dyn_cast<IntToPtrInst>(Cur)) {
      push(ITP->getOperand(0));
    } else if (const auto *Sel = dyn_cast<SelectInst>(Cur)) {
      push(Sel->getTrueValue());
      push(Sel->getFalseValue());
    } else if (const auto *PN = dyn_cast<PHINode>(Cur)) {
      for (const Value *In : PN->incoming_values()) {
        push(In);
      }
    } else if (const auto *IV = dyn_cast<InsertValueInst>(Cur)) {
      push(IV->getAggregateOperand());
      push(IV->getInsertedValueOperand());
    } else if (const auto *EV = dyn_cast<ExtractValueInst>(Cur)) {
      push(EV->getAggregateOperand());
    } else if (const auto *IE = dyn_cast<InsertElementInst>(Cur)) {
      push(IE->getOperand(0));
      push(IE->getOperand(1));
    } else if (const auto *EE = dyn_cast<ExtractElementInst>(Cur)) {
      push(EE->getVectorOperand());
    } else if (const auto *BO = dyn_cast<BinaryOperator>(Cur)) {
      push(BO->getOperand(0));
      push(BO->getOperand(1));
    } else if (const auto *CB = dyn_cast<CallBase>(Cur)) {
      if (isNoopPinRefRegAsm(CB)) {
        push(CB->getArgOperand(0));
      }
    }
  }
  // Conservative bail-out if the worklist hit its bound.
  return !Worklist.empty();
}

static bool storeMayEscapeBase(const StoreInst *SI, const Value *BaseObj) {
  return valueMayDeriveFromBase(SI->getValueOperand(), BaseObj);
}

static bool blockAfterHasAtomicOnSlot(const BasicBlock *BB,
                                      const Instruction *AfterInst,
                                      const Value *Slot) {
  auto It = AfterInst->getIterator();
  ++It;
  for (; It != BB->end(); ++It) {
    const Instruction &I = *It;
    if (const auto *CX = dyn_cast<AtomicCmpXchgInst>(&I)) {
      if (CX->getPointerOperand() == Slot ||
          sameBaseObjectWithPin(CX->getPointerOperand(), Slot)) {
        return true;
      }
    } else if (const auto *RMW = dyn_cast<AtomicRMWInst>(&I)) {
      if (RMW->getPointerOperand() == Slot ||
          sameBaseObjectWithPin(RMW->getPointerOperand(), Slot)) {
        return true;
      }
    } else if (const auto *CB = dyn_cast<CallBase>(&I)) {
      if (isNoopPinRefRegAsm(CB)) {
        continue;
      }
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

// Walk backward from `StopBefore` (or the end of `StartBB`) across up to 8
// unique-predecessor / cold-SATB-diamond hops to prove `AllocInst` dominates
// this point with NO intervening safepoint, invoke, non-leaf call, fence,
// inline asm, atomic CAS/RMW, memory-writing call, or store escaping `BaseObj`.
// Unlike `isFreshZeroedSlot`, prior stores *into* fields of `BaseObj` are
// allowed because writing to a Young object cannot promote it to Old.
static bool isFreshSafepointFree(const Instruction *AllocInst,
                                 const Value *BaseObj,
                                 const BasicBlock *StartBB,
                                 const Instruction *StopBefore) {
  const BasicBlock *AllocBB = AllocInst->getParent();
  const BasicBlock *CurBB = StartBB;
  const BasicBlock *ChildBB = nullptr;

  for (unsigned Hop = 0; Hop < 8; ++Hop) {
    bool ReachedAlloc = (CurBB == AllocBB);
    auto It = CurBB->rbegin();
    auto End = CurBB->rend();
    if (Hop == 0 && StopBefore) {
      It = StopBefore->getReverseIterator();
      if (It != End) ++It;
    }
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
        return false;
      }
      if (const auto *CB = dyn_cast<CallBase>(&I)) {
        if (isNoopPinRefRegAsm(CB)) {
          continue;
        }
        if (const Function *Callee = CB->getCalledFunction()) {
          if (isAtomicHelperName(Callee->getName())) {
            return false;
          }
        }
      }
      if (isSafepointOrBarrier(I)) {
        return false;
      }
      if (const auto *SI = dyn_cast<StoreInst>(&I)) {
        if (storeMayEscapeBase(SI, BaseObj)) {
          return false;
        }
        continue;
      }
      if (I.mayWriteToMemory()) {
        if (const auto *CB = dyn_cast<CallBase>(&I)) {
          if (const Function *Callee = CB->getCalledFunction()) {
            StringRef Name = Callee->getName();
            if (isSatbBarrierName(Name) || isCardBarrierName(Name)) {
              continue;
            }
          }
        }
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

// Match an inline Helix card-table dirtying store (`store i8 1, ptr %cardPtr`)
// in either biased (`cardTableBias[slot >> 9]`) or non-biased
// (`cardTable[(slot - heapBase) >> 9]`) form and extract `OutSlot`.
static bool matchCardMarkStore(const StoreInst *SI,
                               const DataLayout &DL,
                               Value *&OutSlot) {
  if (SI->isVolatile()) return false;
  AtomicOrdering Ord = SI->getOrdering();
  if (Ord == AtomicOrdering::Release ||
      Ord == AtomicOrdering::AcquireRelease ||
      Ord == AtomicOrdering::SequentiallyConsistent) {
    return false;
  }
  auto *CI = dyn_cast<ConstantInt>(SI->getValueOperand());
  if (!CI || CI->getBitWidth() != 8 || !CI->equalsInt(1)) return false;
  auto *CardGEP = dyn_cast<GEPOperator>(SI->getPointerOperand());
  if (!CardGEP || CardGEP->getNumIndices() != 1) return false;
  if (!CardGEP->getSourceElementType()->isIntegerTy(8)) return false;
  auto *BaseLoad = dyn_cast<LoadInst>(CardGEP->getPointerOperand());
  if (!BaseLoad) return false;
  int BaseField = getHelixStateField(BaseLoad->getPointerOperand(), DL);
  if (BaseField != kHelixStateCardTableBiasIdx &&
      BaseField != kHelixStateCardTableIdx) {
    return false;
  }
  auto *Shift = dyn_cast<BinaryOperator>(CardGEP->idx_begin()->get());
  if (!Shift || Shift->getOpcode() != Instruction::LShr) return false;
  auto *ShiftAmt = dyn_cast<ConstantInt>(Shift->getOperand(1));
  if (!ShiftAmt || !ShiftAmt->equalsInt(9)) return false;

  Value *AddrVal = Shift->getOperand(0);
  if (BaseField == kHelixStateCardTableIdx) {
    auto *Sub = dyn_cast<BinaryOperator>(AddrVal);
    if (!Sub || Sub->getOpcode() != Instruction::Sub) return false;
    auto *HeapBaseLd = dyn_cast<LoadInst>(Sub->getOperand(1));
    if (!HeapBaseLd ||
        getHelixStateField(HeapBaseLd->getPointerOperand(), DL) != 4) {
      return false;
    }
    AddrVal = Sub->getOperand(0);
  }
  auto *PTI = dyn_cast<PtrToIntInst>(AddrVal);
  if (!PTI) return false;
  OutSlot = stripCastsZeroGEPsAndPin(PTI->getPointerOperand());
  return true;
}

static bool isFreshZeroedSlotFrom(const Instruction *AllocInst,
                                  const Value *BaseObj,
                                  const Value *Slot,
                                  const BasicBlock *StartBB,
                                  const Instruction *StopBefore,
                                  OptStats &Stats) {
  const DataLayout &DL = AllocInst->getModule()->getDataLayout();
  const BasicBlock *AllocBB = AllocInst->getParent();
  const BasicBlock *CurBB = StartBB;
  const BasicBlock *ChildBB = nullptr;

  for (unsigned Hop = 0; Hop < 8; ++Hop) {
    bool ReachedAlloc = (CurBB == AllocBB);
    auto It = CurBB->rbegin();
    auto End = CurBB->rend();
    if (Hop == 0 && StopBefore) {
      It = StopBefore->getReverseIterator();
      if (It != End) ++It;
    }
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
        if (isNoopPinRefRegAsm(CB)) {
          continue;
        }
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
        const Value *SPtrMut = stripCastsZeroGEPsAndPin(SI->getPointerOperand());
        const Value *SlotMut = stripCastsZeroGEPsAndPin(Slot);
        if (SPtrMut == SlotMut) {
          Stats.SatbSkippedPriorStore++;
          return false;
        }
        if (storeMayEscapeBase(SI, BaseObj)) {
          Stats.SatbSkippedPriorStore++;
          return false;
        }
        const Value *SPtr = SI->getPointerOperand();
        if (stripToBaseObjectWithPin(SPtr) == BaseObj) {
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

static bool isFreshZeroedSlot(const Instruction *AllocInst,
                              const Value *BaseObj,
                              const Value *Slot,
                              const BasicBlock *PredBB,
                              OptStats &Stats) {
  return isFreshZeroedSlotFrom(AllocInst, BaseObj, Slot, PredBB,
                               /*StopBefore=*/nullptr, Stats);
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
    if (CI->arg_size() < 1) continue;
    Value *Slot = CI->getArgOperand(0);
    BasicBlock *ColdBB = CI->getParent();

    // First try matching the classic single-predecessor cold diamond:
    //   if (markingActive) { satb(slot); }
    BasicBlock *PredBB = ColdBB->getSinglePredecessor();
    bool MatchedDiamond = false;
    BasicBlock *MergeBB = nullptr;
    BranchInst *PredBr = nullptr;
    if (PredBB) {
      auto It = ColdBB->begin();
      while (It != ColdBB->end() && &*It != CI) {
        if (!isa<AddrSpaceCastInst>(&*It) && !isa<BitCastInst>(&*It) &&
            !isa<GetElementPtrInst>(&*It)) {
          It = ColdBB->end();
          break;
        }
        ++It;
      }
      if (It != ColdBB->end()) {
        ++It;
        if (It != ColdBB->end()) {
          if (auto *ColdBr = dyn_cast<BranchInst>(&*It)) {
            if (ColdBr->isUnconditional()) {
              MergeBB = ColdBr->getSuccessor(0);
              if (auto *PB = dyn_cast<BranchInst>(PredBB->getTerminator())) {
                if (PB->isConditional()) {
                  bool TrueIsCold = (PB->getSuccessor(0) == ColdBB &&
                                     PB->getSuccessor(1) == MergeBB);
                  bool FalseIsCold = (PB->getSuccessor(1) == ColdBB &&
                                      PB->getSuccessor(0) == MergeBB);
                  if (TrueIsCold || FalseIsCold) {
                    PredBr = PB;
                    MatchedDiamond = true;
                  }
                }
              }
            }
          }
        }
      }
    }

    const Value *BaseObj = stripToBaseObjectWithPin(Slot);
    bool Elide = false;
    bool IsNonHeap = false;

    if (MatchedDiamond) {
      // Never elide atomic CAS / RMW barriers.
      if (mergeBlockHasAtomicOnSlot(MergeBB, Slot)) {
        Stats.SatbSkippedAtomic++;
        continue;
      }
      if (isNonHeapTarget(BaseObj)) {
        Elide = true;
        IsNonHeap = true;
      } else if (const Instruction *AllocInst = getFreshAllocInst(BaseObj)) {
        if (isFreshZeroedSlot(AllocInst, BaseObj, Slot, PredBB, Stats)) {
          Elide = true;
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
      continue;
    }

    // Fallback: direct SATB call (no diamond), e.g. large functions where
    // HelixLowering emits `call void @scalanative_GC_helix_satb_fast(ptr %slot)`.
    if (blockAfterHasAtomicOnSlot(ColdBB, CI, Slot)) {
      Stats.SatbSkippedAtomic++;
      continue;
    }
    if (isNonHeapTarget(BaseObj)) {
      Elide = true;
      IsNonHeap = true;
    } else if (const Instruction *AllocInst = getFreshAllocInst(BaseObj)) {
      if (isFreshZeroedSlotFrom(AllocInst, BaseObj, Slot, ColdBB, CI, Stats)) {
        Elide = true;
      }
    }
    if (!Elide) continue;

    CI->eraseFromParent();
    Stats.SatbElidedDirect++;
    if (IsNonHeap) {
      Stats.SatbElidedNonHeap++;
    } else {
      Stats.SatbElidedFresh++;
    }
    Changed++;
  }

  // 2. Clean-room post-write card-table mark elision:
  //    (a) Null-store (`store ptr addrspace(1) null, ptr %Slot`) immediately
  //        followed by either inline card mark (biased or non-biased) or
  //        `scalanative_GC_helix_card_fast(%Slot)`.
  //    (b) Non-heap target (`alloca` / constant `GlobalVariable`) for both
  //        inline card marks and `card_fast`.
  //    (c) Fresh young-only allocation (`scalanative_GC_alloc_small`) with no
  //        intervening safepoint, atomic, memory-writing call, or escape.
  SmallVector<std::pair<StoreInst *, unsigned>, 16> DeadCardStores;
  SmallVector<std::pair<CallInst *, unsigned>, 16> DeadCardCalls;
  enum CardElideKind : unsigned { CE_Null = 0, CE_FastNull, CE_NonHeap, CE_Fresh };

  for (BasicBlock &BB : F) {
    StoreInst *LastNullStore = nullptr;
    for (Instruction &I : BB) {
      if (auto *CI = dyn_cast<CallInst>(&I)) {
        if (const Function *Callee = CI->getCalledFunction()) {
          if (isCardBarrierName(Callee->getName()) && CI->arg_size() >= 1) {
            Value *Slot = CI->getArgOperand(0);
            const Value *BaseObj = stripToBaseObjectWithPin(Slot);
            bool Elided = false;
            if (LastNullStore &&
                stripCastsZeroGEPsAndPin(Slot) ==
                    stripCastsZeroGEPsAndPin(LastNullStore->getPointerOperand())) {
              DeadCardCalls.emplace_back(CI, CE_FastNull);
              Elided = true;
            } else if (isNonHeapTarget(BaseObj)) {
              DeadCardCalls.emplace_back(CI, CE_NonHeap);
              Elided = true;
            } else if (const Instruction *AllocInst = getFreshAllocInst(BaseObj)) {
              if (isYoungOnlyFreshAllocInst(AllocInst) &&
                  isFreshSafepointFree(AllocInst, BaseObj, &BB, CI)) {
                DeadCardCalls.emplace_back(CI, CE_Fresh);
                Elided = true;
              }
            }
            if (Elided) {
              LastNullStore = nullptr;
              continue;
            }
          }
        }
      }

      if (auto *CB = dyn_cast<CallBase>(&I)) {
        if (isNoopPinRefRegAsm(CB)) {
          continue;
        }
      }
      if (isSafepointOrBarrier(I) || isa<AtomicCmpXchgInst>(&I) ||
          isa<AtomicRMWInst>(&I) ||
          (isa<CallBase>(&I) && I.mayWriteToMemory())) {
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
        Value *CardSlot = nullptr;
        if (matchCardMarkStore(SI, DL, CardSlot)) {
          const Value *BaseObj = stripToBaseObjectWithPin(CardSlot);
          if (LastNullStore &&
              stripCastsZeroGEPsAndPin(CardSlot) ==
                  stripCastsZeroGEPsAndPin(LastNullStore->getPointerOperand())) {
            DeadCardStores.emplace_back(SI, CE_Null);
          } else if (isNonHeapTarget(BaseObj)) {
            DeadCardStores.emplace_back(SI, CE_NonHeap);
          } else if (const Instruction *AllocInst = getFreshAllocInst(BaseObj)) {
            if (isYoungOnlyFreshAllocInst(AllocInst) &&
                isFreshSafepointFree(AllocInst, BaseObj, &BB, SI)) {
              DeadCardStores.emplace_back(SI, CE_Fresh);
            }
          }
        }
        LastNullStore = nullptr;
      }
    }
  }
  for (auto &Entry : DeadCardStores) {
    StoreInst *SI = Entry.first;
    Instruction *Addr = dyn_cast<Instruction>(SI->getPointerOperand());
    SI->eraseFromParent();
    if (Addr) eraseIfTriviallyDead(Addr);
    if (Entry.second == CE_Null) {
      Stats.CardElidedNull++;
    } else if (Entry.second == CE_NonHeap) {
      Stats.CardElidedNonHeap++;
    } else {
      Stats.CardElidedFresh++;
    }
    Changed++;
  }
  for (auto &Entry : DeadCardCalls) {
    Entry.first->eraseFromParent();
    if (Entry.second == CE_FastNull) {
      Stats.CardElidedFastNull++;
    } else if (Entry.second == CE_NonHeap) {
      Stats.CardElidedNonHeap++;
    } else {
      Stats.CardElidedFresh++;
    }
    Changed++;
  }

  return Changed;
}

static bool matchZeroCompare(const Value *Cond, const Value *&OutVal,
                             bool &OutIsEq) {
  const auto *IC = dyn_cast_or_null<ICmpInst>(Cond);
  if (!IC || !IC->isEquality()) return false;
  const auto *C0 = dyn_cast<ConstantInt>(IC->getOperand(0));
  const auto *C1 = dyn_cast<ConstantInt>(IC->getOperand(1));
  if (C1 && C1->isZero() && !C0) {
    OutVal = IC->getOperand(0);
    OutIsEq = (IC->getPredicate() == CmpInst::ICMP_EQ);
    return true;
  }
  if (C0 && C0->isZero() && !C1) {
    OutVal = IC->getOperand(1);
    OutIsEq = (IC->getPredicate() == CmpInst::ICMP_EQ);
    return true;
  }
  return false;
}

struct CrefDecodeInfo {
  LoadInst *SlotLoad = nullptr;
  Value *Slot = nullptr;
  Value *CanonBase = nullptr; // nullptr for immutable state field 6 (or 6/7)
  uint64_t Shift = 0;
  bool IsDynamicStaticOrHeap = false;
};

struct CrefLBKey {
  Value *Slot = nullptr;
  Value *CanonBase = nullptr;
  uint64_t Shift = 0;
  bool IsDynamic = false;

  bool operator==(const CrefLBKey &O) const {
    return Slot == O.Slot && CanonBase == O.CanonBase &&
           Shift == O.Shift && IsDynamic == O.IsDynamic;
  }
};

struct CrefLBKeyInfo {
  static CrefLBKey getEmptyKey() {
    return {DenseMapInfo<Value *>::getEmptyKey(), nullptr, 0, false};
  }
  static CrefLBKey getTombstoneKey() {
    return {DenseMapInfo<Value *>::getTombstoneKey(), nullptr, 0, false};
  }
  static unsigned getHashValue(const CrefLBKey &K) {
    return hash_combine(DenseMapInfo<Value *>::getHashValue(K.Slot),
                        DenseMapInfo<Value *>::getHashValue(K.CanonBase),
                        K.Shift, K.IsDynamic);
  }
  static bool isEqual(const CrefLBKey &A, const CrefLBKey &B) {
    return A == B;
  }
};

static bool matchCrefBase(Value *BaseVal, const Value *RefVal,
                          const DataLayout &DL, Value *&OutCanonBase,
                          bool &OutIsDynamic) {
  if (auto *LI = dyn_cast<LoadInst>(BaseVal)) {
    if (!LI->isVolatile() && !LI->isAtomic() &&
        getHelixStateField(LI->getPointerOperand(), DL) == 6) {
      OutCanonBase = nullptr;
      OutIsDynamic = false;
      return true;
    }
  }
  if (auto *SI = dyn_cast<SelectInst>(BaseVal)) {
    auto *LT = dyn_cast<LoadInst>(SI->getTrueValue());
    auto *LF = dyn_cast<LoadInst>(SI->getFalseValue());
    if (LT && LF && !LT->isVolatile() && !LT->isAtomic() &&
        !LF->isVolatile() && !LF->isAtomic()) {
      int FT = getHelixStateField(LT->getPointerOperand(), DL);
      int FF = getHelixStateField(LF->getPointerOperand(), DL);
      if ((FT == 7 && FF == 6) || (FT == 6 && FF == 7)) {
        const auto *IC = dyn_cast<ICmpInst>(SI->getCondition());
        if (!IC) return false;
        CmpInst::Predicate Pred = IC->getPredicate();
        const ConstantInt *ThreshCI = nullptr;
        const Value *CmpLHS = nullptr;
        if (IC->getOperand(0) == RefVal) {
          CmpLHS = IC->getOperand(0);
          ThreshCI = dyn_cast<ConstantInt>(IC->getOperand(1));
        } else if (IC->getOperand(1) == RefVal) {
          CmpLHS = IC->getOperand(1);
          ThreshCI = dyn_cast<ConstantInt>(IC->getOperand(0));
          Pred = IC->getSwappedPredicate();
        }
        if (!CmpLHS || !ThreshCI || ThreshCI->getBitWidth() != 32) {
          return false;
        }
        constexpr uint64_t kStaticTag = 0xf8000000ULL;
        constexpr uint64_t kStaticTagMinus1 = 0xf7ffffffULL;
        uint64_t Thresh = ThreshCI->getZExtValue();
        bool TrueIsStatic =
            (Pred == CmpInst::ICMP_UGE && Thresh == kStaticTag) ||
            (Pred == CmpInst::ICMP_UGT && Thresh == kStaticTagMinus1);
        bool TrueIsHeap =
            (Pred == CmpInst::ICMP_ULT && Thresh == kStaticTag) ||
            (Pred == CmpInst::ICMP_ULE && Thresh == kStaticTagMinus1);
        if ((TrueIsStatic && FT == 7 && FF == 6) ||
            (TrueIsHeap && FT == 6 && FF == 7)) {
          OutCanonBase = nullptr;
          OutIsDynamic = true;
          return true;
        }
        return false;
      }
    }
  }
  OutCanonBase = BaseVal;
  OutIsDynamic = false;
  return true;
}

// Match Helix compressed-reference decode chains produced by LLVM -O2:
//   Form A (select):
//     select (icmp eq %r, 0), null, inttoptr (add (shl (zext %r), S), %base)
//     select (icmp ne %r, 0), inttoptr (add (shl (zext %r), S), %base), null
//   Form B (and + sext):
//     inttoptr (and (add (shl (zext %r), S), %base), (sext (icmp ne %r, 0)))
// Both operand orders for `add`, `and`, and `icmp eq/ne 0, %r` are accepted.
// Requires `%r` to be a non-atomic, non-volatile integer load.
static bool matchCompressedRefDecode(Value *V, const DataLayout &DL,
                                     CrefDecodeInfo &Out) {
  V = stripCastsZeroGEPsAndPin(V);
  if (!V) return false;

  const Value *CondVal = nullptr;
  Value *SumVal = nullptr;

  if (auto *Sel = dyn_cast<SelectInst>(V)) {
    bool IsEq = false;
    if (!matchZeroCompare(Sel->getCondition(), CondVal, IsEq)) return false;
    Value *DecodedPtr = nullptr;
    if (IsEq && isa<ConstantPointerNull>(Sel->getTrueValue())) {
      DecodedPtr = Sel->getFalseValue();
    } else if (!IsEq && isa<ConstantPointerNull>(Sel->getFalseValue())) {
      DecodedPtr = Sel->getTrueValue();
    } else {
      return false;
    }
    DecodedPtr = stripCastsZeroGEPsAndPin(DecodedPtr);
    auto *ITP = dyn_cast<IntToPtrInst>(DecodedPtr);
    if (!ITP) return false;
    SumVal = ITP->getOperand(0);
  } else if (auto *ITP = dyn_cast<IntToPtrInst>(V)) {
    auto *And = dyn_cast<BinaryOperator>(ITP->getOperand(0));
    if (!And || And->getOpcode() != Instruction::And) return false;
    Value *Op0 = And->getOperand(0);
    Value *Op1 = And->getOperand(1);
    auto matchMask = [&](Value *M) -> bool {
      auto *SExt = dyn_cast<SExtInst>(M);
      if (!SExt || !SExt->getSrcTy()->isIntegerTy(1)) return false;
      bool IsEq = false;
      if (!matchZeroCompare(SExt->getOperand(0), CondVal, IsEq)) return false;
      return !IsEq;
    };
    if (matchMask(Op0)) {
      SumVal = Op1;
    } else if (matchMask(Op1)) {
      SumVal = Op0;
    } else {
      return false;
    }
  } else {
    return false;
  }

  auto *Add = dyn_cast_or_null<BinaryOperator>(SumVal);
  if (!Add || Add->getOpcode() != Instruction::Add) return false;

  auto matchShiftedRef = [&](Value *Cand, LoadInst *&OutLoad,
                             uint64_t &OutShift) -> bool {
    auto *Shl = dyn_cast<BinaryOperator>(Cand);
    if (!Shl || Shl->getOpcode() != Instruction::Shl) return false;
    auto *ShiftCI = dyn_cast<ConstantInt>(Shl->getOperand(1));
    if (!ShiftCI || ShiftCI->getBitWidth() > 64 || ShiftCI->getZExtValue() != 3) {
      return false;
    }
    auto *ZExt = dyn_cast<ZExtInst>(Shl->getOperand(0));
    if (!ZExt) return false;
    auto *LI = dyn_cast<LoadInst>(ZExt->getOperand(0));
    if (!LI || LI->isVolatile() || LI->isAtomic() ||
        !LI->getType()->isIntegerTy(32)) {
      return false;
    }
    if (LI != CondVal) return false;
    OutLoad = LI;
    OutShift = ShiftCI->getZExtValue();
    return true;
  };

  LoadInst *SlotLoad = nullptr;
  uint64_t Shift = 0;
  Value *BaseVal = nullptr;
  if (matchShiftedRef(Add->getOperand(0), SlotLoad, Shift)) {
    BaseVal = Add->getOperand(1);
  } else if (matchShiftedRef(Add->getOperand(1), SlotLoad, Shift)) {
    BaseVal = Add->getOperand(0);
  } else {
    return false;
  }

  Value *CanonBase = nullptr;
  bool IsDynamic = false;
  if (!matchCrefBase(BaseVal, SlotLoad, DL, CanonBase, IsDynamic)) {
    return false;
  }

  Out.SlotLoad = SlotLoad;
  Out.Slot = stripPureCastsAndZeroGEPs(SlotLoad->getPointerOperand());
  Out.CanonBase = CanonBase;
  Out.Shift = Shift;
  Out.IsDynamicStaticOrHeap = IsDynamic;
  return Out.Slot != nullptr;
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
      if (const auto *CB = dyn_cast<CallBase>(Usr)) {
        if (isNoopPinRefRegAsm(CB)) {
          if (Visited.insert(Usr).second) {
            Worklist.push_back(Usr);
          }
          continue;
        }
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
    if (auto *CB = dyn_cast<CallBase>(&*It)) {
      if (!isNoopPinRefRegAsm(CB)) return false;
      for (const User *U : CB->users()) {
        const auto *UI = dyn_cast<Instruction>(U);
        if (!UI || UI->getParent() != ColdBB) return false;
      }
    } else if (!isa<AddrSpaceCastInst>(&*It) && !isa<BitCastInst>(&*It) &&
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
  // Allow GVN/PRE-inserted pure trailing loads (e.g. `%.pre = load i8, ptr
  // @scalanative_GC_helix_state`) and `icmp` instructions between the barrier
  // call (plus optional cast) and the unconditional branch to MergeBB, as long
  // as every use stays inside ColdBB or feeds a MergeBB PHI on the ColdBB edge.
  SmallVector<Instruction *, 4> TrailingInsts;
  while (It != ColdBB->end() && !isa<BranchInst>(&*It)) {
    if (auto *LI = dyn_cast<LoadInst>(&*It)) {
      if (LI->isVolatile() || LI->isAtomic()) return false;
    } else if (!isa<ICmpInst>(&*It)) {
      return false;
    }
    TrailingInsts.push_back(&*It);
    ++It;
  }
  if (It == ColdBB->end()) return false;
  auto *ColdBr = dyn_cast<BranchInst>(&*It);
  if (!ColdBr || !ColdBr->isUnconditional()) return false;
  BasicBlock *MergeBB = ColdBr->getSuccessor(0);
  if (!MergeBB->hasNPredecessorsOrMore(2)) return false;
  for (Instruction *TI : TrailingInsts) {
    for (const Use &U : TI->uses()) {
      const auto *UI = dyn_cast<Instruction>(U.getUser());
      if (!UI) return false;
      if (UI->getParent() == ColdBB) continue;
      const auto *PN = dyn_cast<PHINode>(UI);
      if (!PN || PN->getParent() != MergeBB ||
          PN->getIncomingBlock(U) != ColdBB) {
        return false;
      }
    }
  }

  auto *PredBr = dyn_cast<BranchInst>(PredBB->getTerminator());
  if (!PredBr || !PredBr->isConditional()) return false;
  bool TrueIsCold = (PredBr->getSuccessor(0) == ColdBB &&
                     PredBr->getSuccessor(1) == MergeBB);
  bool FalseIsCold = (PredBr->getSuccessor(1) == ColdBB &&
                      PredBr->getSuccessor(0) == MergeBB);
  if (!TrueIsCold && !FalseIsCold) return false;

  if (Cast && !CI->hasOneUse()) return false;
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

static bool stripToBaseAndConstantOffsetWithPin(const Value *Ptr,
                                                const DataLayout &DL,
                                                const Value *&Base,
                                                int64_t &Offset) {
  unsigned BitWidth = DL.getIndexTypeSizeInBits(Ptr->getType());
  APInt Off(BitWidth, 0);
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
      APInt GepOff(BitWidth, 0);
      if (!GEP->accumulateConstantOffset(DL, GepOff)) return false;
      Off += GepOff;
      Ptr = GEP->getPointerOperand();
      continue;
    }
    if (const auto *CB = dyn_cast<CallBase>(Ptr)) {
      if (isNoopPinRefRegAsm(CB)) {
        Ptr = CB->getArgOperand(0);
        continue;
      }
    }
    break;
  }
  if (!Off.isSignedIntN(64)) return false;
  Base = Ptr;
  Offset = Off.getSExtValue();
  return true;
}

static bool mayOverlapLoadBarrierSlot(const LoadInst *ColdLI,
                                      const Value *Slot,
                                      const DataLayout &DL) {
  if (!Slot) return false;
  const Value *LoadPtr = ColdLI->getPointerOperand();
  if (!sameBaseObjectWithPin(LoadPtr, Slot)) return false;
  const Value *LoadBase = nullptr;
  const Value *SlotBase = nullptr;
  int64_t LoadOff = 0;
  int64_t SlotOff = 0;
  if (!stripToBaseAndConstantOffsetWithPin(LoadPtr, DL, LoadBase, LoadOff) ||
      !stripToBaseAndConstantOffsetWithPin(Slot, DL, SlotBase, SlotOff) ||
      LoadBase != SlotBase) {
    return true;
  }
  TypeSize LoadTS = DL.getTypeStoreSize(ColdLI->getType());
  if (LoadTS.isScalable()) return true;
  uint64_t LoadSize = LoadTS.getFixedValue();
  const uint64_t SlotSize = 8;
  __int128 LStart = LoadOff;
  __int128 LEnd = LStart + static_cast<__int128>(LoadSize);
  __int128 SStart = SlotOff;
  __int128 SEnd = SStart + static_cast<__int128>(SlotSize);
  return !(LEnd <= SStart || SEnd <= LStart);
}

static bool isEquivalentSidePhiValue(const Value *ColdVal,
                                     const Value *PredVal,
                                     const MatchedLoadBarrier &M,
                                     const DataLayout &DL) {
  if (ColdVal == PredVal) return true;

  auto *ColdLI = dyn_cast<LoadInst>(ColdVal);
  auto *PredLI = dyn_cast<LoadInst>(PredVal);
  if (!ColdLI || !PredLI) return false;
  if (ColdLI->getParent() != M.ColdBB) return false;
  if (PredLI->getParent() != M.PredBB) return false;
  if (ColdLI->isVolatile() || ColdLI->isAtomic()) return false;
  if (PredLI->isVolatile() || PredLI->isAtomic()) return false;
  if (ColdLI->getPointerAddressSpace() != PredLI->getPointerAddressSpace()) {
    return false;
  }

  const Value *ColdPtr = ColdLI->getPointerOperand()->stripPointerCasts();
  const Value *PredPtr = PredLI->getPointerOperand()->stripPointerCasts();
  if (ColdPtr != PredPtr) return false;
  if (isStateGVPointer(ColdPtr, DL)) return false;
  if (mayOverlapLoadBarrierSlot(ColdLI, M.Slot, DL)) return false;

  for (BasicBlock::const_iterator It = std::next(PredLI->getIterator()),
                                  End = M.PredBr->getIterator();
       It != End; ++It) {
    if (const auto *CB = dyn_cast<CallBase>(&*It)) {
      if (isa<DbgInfoIntrinsic>(CB) || isNoopPinRefRegAsm(CB)) continue;
      return false;
    }
    if (const auto *LI = dyn_cast<LoadInst>(&*It)) {
      if (LI->isAtomic() || LI->isVolatile()) return false;
    }
    if (It->mayWriteToMemory() || It->isFenceLike()) return false;
  }
  return true;
}

static bool canRemoveLoadBarrierDiamond(const MatchedLoadBarrier &M,
                                        const DataLayout &DL) {
  for (const PHINode &PN : M.MergeBB->phis()) {
    if (&PN == M.MergePhi) continue;
    int ColdIdx = PN.getBasicBlockIndex(M.ColdBB);
    int PredIdx = PN.getBasicBlockIndex(M.PredBB);
    if (ColdIdx < 0 || PredIdx < 0) return false;
    if (!isEquivalentSidePhiValue(PN.getIncomingValue(ColdIdx),
                                  PN.getIncomingValue(PredIdx), M, DL)) {
      return false;
    }
  }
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

static bool isSlotDisjointFromStore(const Value *Slot,
                                    const StoreInst *SI,
                                    const DataLayout &DL,
                                    uint64_t SlotSize = 8) {
  if (!Slot || !SI) return false;
  const Value *StorePtr = SI->getPointerOperand();
  if (SI->isVolatile() || SI->isAtomic() || isStateGVPointer(StorePtr, DL)) {
    return false;
  }
  const Value *StoreBase = stripToBaseObject(StorePtr);
  if (isDisjointFromStore(Slot, StoreBase)) return true;
  unsigned SlotAS = Slot->getType()->getPointerAddressSpace();
  unsigned StoreAS = StorePtr->getType()->getPointerAddressSpace();
  if (DL.getPointerSizeInBits(SlotAS) != DL.getPointerSizeInBits(StoreAS)) {
    return false;
  }
  if (!sameBaseObjectWithPin(Slot, StorePtr)) return false;
  const Value *SlotObj = nullptr;
  const Value *StoreObj = nullptr;
  int64_t SlotOff = 0;
  int64_t StoreOff = 0;
  if (!stripToBaseAndConstantOffsetWithPin(Slot, DL, SlotObj, SlotOff) ||
      !stripToBaseAndConstantOffsetWithPin(StorePtr, DL, StoreObj, StoreOff) ||
      SlotObj != StoreObj) {
    return false;
  }
  TypeSize StoreTS = DL.getTypeStoreSize(SI->getValueOperand()->getType());
  if (StoreTS.isScalable()) return false;
  uint64_t StoreSize = StoreTS.getFixedValue();
  __int128 SStart = SlotOff;
  __int128 SEnd = SStart + static_cast<__int128>(SlotSize);
  __int128 WStart = StoreOff;
  __int128 WEnd = WStart + static_cast<__int128>(StoreSize);
  return SEnd <= WStart || WEnd <= SStart;
}

// Verify that no safepoint, non-leaf call, atomic sync boundary,
// volatile/atomic store, or possibly-aliasing store occurs between `Start`
// (inclusive) and `Stop` (exclusive) in the same basic block.
static bool isInstRangeCleanForSlot(const Instruction *Start,
                                    const Instruction *Stop,
                                    const Value *CanonSlot,
                                    const DataLayout &DL) {
  for (const Instruction *Cur = Start; Cur != nullptr;
       Cur = Cur->getNextNode()) {
    if (Cur == Stop) return true;
    if (const auto *CB = dyn_cast<CallBase>(Cur)) {
      if (isNoopPinRefRegAsm(CB)) continue;
    }
    if (isSafepointOrBarrier(*Cur) || isa<AtomicCmpXchgInst>(Cur) ||
        isa<AtomicRMWInst>(Cur) ||
        (isa<CallBase>(Cur) && Cur->mayWriteToMemory())) {
      return false;
    }
    if (const auto *SI = dyn_cast<StoreInst>(Cur)) {
      if (isSyncBoundaryStore(SI) || SI->isVolatile() || SI->isAtomic()) {
        return false;
      }
      if (isCardOrCsetTableStore(SI, DL)) continue;
      if (!isSlotDisjointFromStore(CanonSlot, SI, DL)) {
        return false;
      }
    }
  }
  return false;
}

// Verify that no safepoint, non-leaf call, atomic sync boundary,
// volatile/atomic store, or possibly-aliasing store occurs between `SlotLoad`
// and `BarrierInst`. Accepts same-BB paths and 1-hop single-predecessor
// cold-block edges (e.g., after JumpThreading merges two barrier cold blocks).
static bool isSlotLoadCleanToBarrier(const LoadInst *SlotLoad,
                                     const Value *CanonSlot,
                                     const Instruction *BarrierInst,
                                     const DataLayout &DL) {
  if (!SlotLoad || !CanonSlot || !BarrierInst) return false;
  const BasicBlock *LoadBB = SlotLoad->getParent();
  const BasicBlock *BarrierBB = BarrierInst->getParent();
  if (LoadBB == BarrierBB) {
    return isInstRangeCleanForSlot(SlotLoad->getNextNode(), BarrierInst,
                                   CanonSlot, DL);
  }
  if (BarrierBB->getSinglePredecessor() == LoadBB) {
    if (!isa<BranchInst>(LoadBB->getTerminator())) return false;
    return isInstRangeCleanForSlot(SlotLoad->getNextNode(),
                                   LoadBB->getTerminator(), CanonSlot, DL) &&
           isInstRangeCleanForSlot(&BarrierBB->front(), BarrierInst,
                                   CanonSlot, DL);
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
      if (isOnlyNullChecks(M.MergePhi) && canRemoveLoadBarrierDiamond(M, DL)) {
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
  using LBCrefPhiCacheTy = SmallDenseMap<CrefLBKey, PHINode *, 8, CrefLBKeyInfo>;
  using LBCrefCallCacheTy = SmallDenseMap<CrefLBKey, CallInst *, 8, CrefLBKeyInfo>;
  using LBForwardedMapTy = SmallDenseMap<Value *, CallInst *, 8>;

  struct BBCache {
    LBCacheTy Phis;
    LBCallCacheTy Calls;
    LBCrefPhiCacheTy CrefPhis;
    LBCrefCallCacheTy CrefCalls;
    LBForwardedMapTy ForwardedVals;

    void clear() {
      Phis.clear();
      Calls.clear();
      CrefPhis.clear();
      CrefCalls.clear();
      ForwardedVals.clear();
    }
  };

  DenseMap<BasicBlock *, BBCache> ExitCache;
  SmallVector<std::pair<MatchedLoadBarrier, PHINode *>, 16> DupToRemove;
  SmallVector<std::pair<CallInst *, CallInst *>, 16> DupCallsToReplace;

  auto intersectMap = [&DT](auto &Dst, const auto &First,
                            const SmallVectorImpl<BasicBlock *> &Preds,
                            BasicBlock *BB, auto GetExitMap) {
    for (const auto &Entry : First) {
      bool SameInAll = true;
      for (size_t i = 1; i < Preds.size(); ++i) {
        const auto &Other = GetExitMap(Preds[i]);
        auto OIt = Other.find(Entry.first);
        if (OIt == Other.end() || OIt->second != Entry.second) {
          SameInAll = false;
          break;
        }
      }
      if (SameInAll && DT.dominates(Entry.second->getParent(), BB)) {
        Dst[Entry.first] = Entry.second;
      }
    }
  };

  ReversePostOrderTraversal<Function *> RPOT(&F);
  for (BasicBlock *BB : RPOT) {
    BBCache Cache;
    if (BasicBlock *SinglePred = BB->getUniquePredecessor()) {
      auto It = ExitCache.find(SinglePred);
      if (It != ExitCache.end()) Cache = It->second;
    } else {
      auto BIt = BarrierByMergeBB.find(BB);
      if (BIt != BarrierByMergeBB.end() && BB->hasNPredecessors(2) &&
          DT.dominates(BIt->second.PredBB, BB)) {
        auto It = ExitCache.find(BIt->second.PredBB);
        if (It != ExitCache.end()) Cache = It->second;
      } else {
        SmallVector<BasicBlock *, 8> Preds;
        bool TooManyPreds = false;
        for (BasicBlock *P : predecessors(BB)) {
          if (llvm::is_contained(Preds, P)) continue;
          if (Preds.size() == 8) {
            TooManyPreds = true;
            break;
          }
          Preds.push_back(P);
        }
        if (!TooManyPreds && Preds.size() >= 2) {
          bool AllVisited = true;
          for (BasicBlock *P : Preds) {
            if (ExitCache.find(P) == ExitCache.end()) {
              AllVisited = false;
              break;
            }
          }
          if (AllVisited) {
            const BBCache &First = ExitCache[Preds[0]];
            intersectMap(Cache.Phis, First.Phis, Preds, BB,
                         [&](BasicBlock *P) -> const LBCacheTy & {
                           return ExitCache[P].Phis;
                         });
            intersectMap(Cache.Calls, First.Calls, Preds, BB,
                         [&](BasicBlock *P) -> const LBCallCacheTy & {
                           return ExitCache[P].Calls;
                         });
            intersectMap(Cache.CrefPhis, First.CrefPhis, Preds, BB,
                         [&](BasicBlock *P) -> const LBCrefPhiCacheTy & {
                           return ExitCache[P].CrefPhis;
                         });
            intersectMap(Cache.CrefCalls, First.CrefCalls, Preds, BB,
                         [&](BasicBlock *P) -> const LBCrefCallCacheTy & {
                           return ExitCache[P].CrefCalls;
                         });
            intersectMap(Cache.ForwardedVals, First.ForwardedVals, Preds, BB,
                         [&](BasicBlock *P) -> const LBForwardedMapTy & {
                           return ExitCache[P].ForwardedVals;
                         });
          }
        }
      }
    }

    // Check if BB is the MergeBB of a surviving matched 2-pred load barrier.
    auto BIt = BarrierByMergeBB.find(BB);
    if (BIt != BarrierByMergeBB.end()) {
      MatchedLoadBarrier M = BIt->second;
      if (!Erased.count(M.CI) && M.MergeBB->hasNPredecessors(2)) {
        Value *RawSlot = stripPureCastsAndZeroGEPs(M.Slot);
        Value *RawVal = stripCastsZeroGEPsAndPin(M.OrigVal);
        LBKeyTy Key(RawSlot, RawVal);
        CrefDecodeInfo Cref;
        bool IsCref = matchCompressedRefDecode(M.OrigVal, DL, Cref) &&
                      Cref.Slot == RawSlot &&
                      isSlotLoadCleanToBarrier(Cref.SlotLoad, RawSlot, M.PredBr, DL);
        bool CanRemove = canRemoveLoadBarrierDiamond(M, DL);
        auto CIt = Cache.Phis.find(Key);
        if (CanRemove && CIt != Cache.Phis.end() && CIt->second != M.MergePhi &&
            CIt->second->getType() == M.MergePhi->getType()) {
          DupToRemove.emplace_back(M, CIt->second);
          Erased.insert(M.CI);
        } else if (IsCref) {
          CrefLBKey CKey{Cref.Slot, Cref.CanonBase, Cref.Shift,
                         Cref.IsDynamicStaticOrHeap};
          auto CCIt = Cache.CrefPhis.find(CKey);
          if (CanRemove && CCIt != Cache.CrefPhis.end() &&
              CCIt->second != M.MergePhi &&
              CCIt->second->getType() == M.MergePhi->getType()) {
            DupToRemove.emplace_back(M, CCIt->second);
            Erased.insert(M.CI);
          } else {
            Cache.Phis[Key] = M.MergePhi;
            Cache.CrefPhis[CKey] = M.MergePhi;
          }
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
            Value *RawVal = stripCastsZeroGEPsAndPin(CI->getArgOperand(0));
            Value *RawSlot = stripPureCastsAndZeroGEPs(CI->getArgOperand(1));
            LBKeyTy Key(RawSlot, RawVal);
            CrefDecodeInfo Cref;
            bool IsCref =
                matchCompressedRefDecode(CI->getArgOperand(0), DL, Cref) &&
                Cref.Slot == RawSlot &&
                isSlotLoadCleanToBarrier(Cref.SlotLoad, RawSlot, CI, DL);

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

            // Duplicate compressed-ref barrier reloading the same canonical slot.
            if (IsCref) {
              CrefLBKey CKey{Cref.Slot, Cref.CanonBase, Cref.Shift,
                             Cref.IsDynamicStaticOrHeap};
              auto CCIt = Cache.CrefCalls.find(CKey);
              if (CCIt != Cache.CrefCalls.end() && CCIt->second != CI &&
                  CCIt->second->getType() == CI->getType()) {
                DupCallsToReplace.emplace_back(CI, CCIt->second);
                Erased.insert(CI);
                continue;
              }
              Cache.CrefCalls[CKey] = CI;
            }

            Cache.Calls[Key] = CI;
            Cache.ForwardedVals[stripPureCastsAndZeroGEPs(CI)] = CI;
            continue;
          }
        }
      }

      if (auto *CB = dyn_cast<CallBase>(&I)) {
        if (isNoopPinRefRegAsm(CB)) {
          continue;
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
        if (isStateGVPointer(SI->getPointerOperand(), DL)) {
          Cache.clear();
          continue;
        }
        if (isSyncBoundaryStore(SI) || SI->isVolatile() || SI->isAtomic()) {
          Cache.clear();
          continue;
        }
        // Retain Cache.ForwardedVals: a non-atomic, non-volatile, non-state
        // store cannot un-forward an SSA value already returned by a barrier.
        SmallVector<LBKeyTy, 4> PhiToDrop;
        for (auto &Entry : Cache.Phis) {
          if (!isSlotDisjointFromStore(Entry.first.first, SI, DL)) {
            PhiToDrop.push_back(Entry.first);
          }
        }
        for (const LBKeyTy &K : PhiToDrop) {
          Cache.Phis.erase(K);
        }
        SmallVector<LBKeyTy, 4> CallToDrop;
        for (auto &Entry : Cache.Calls) {
          if (!isSlotDisjointFromStore(Entry.first.first, SI, DL)) {
            CallToDrop.push_back(Entry.first);
          }
        }
        for (const LBKeyTy &K : CallToDrop) {
          Cache.Calls.erase(K);
        }
        SmallVector<CrefLBKey, 4> CrefPhiToDrop;
        for (auto &Entry : Cache.CrefPhis) {
          if (!isSlotDisjointFromStore(Entry.first.Slot, SI, DL, 4)) {
            CrefPhiToDrop.push_back(Entry.first);
          }
        }
        for (const CrefLBKey &K : CrefPhiToDrop) {
          Cache.CrefPhis.erase(K);
        }
        SmallVector<CrefLBKey, 4> CrefCallToDrop;
        for (auto &Entry : Cache.CrefCalls) {
          if (!isSlotDisjointFromStore(Entry.first.Slot, SI, DL, 4)) {
            CrefCallToDrop.push_back(Entry.first);
          }
        }
        for (const CrefLBKey &K : CrefCallToDrop) {
          Cache.CrefCalls.erase(K);
        }
        continue;
      }
    }

    ExitCache[BB] = std::move(Cache);
  }

  for (auto &Pair : DupToRemove) {
    if (!canRemoveLoadBarrierDiamond(Pair.first, DL)) continue;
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

// Safely apply proven cold/leaf/nounwind/nofree/willreturn attributes to
// recognized Helix barrier slow paths.
// - Never mutates calling conventions (calling convention is owned by
//   `HelixConstants.h` / `HelixLLVMCodeGen.scala`).
// - Never adds `nosync` (barriers use atomic operations on shared GC state).
// - Never adds `nofree` to SATB / LVB / weak_ref_get / clone_barrier helpers
//   that transitively reach `HelixWorkQueue_PushItems` (`malloc`/`free`).
// - Never marks `scalanative_GC_helix_arraycopy_refs` as `gc-leaf-function`
//   (it calls `scalanative_GC_yield()`).
static unsigned applyBarrierFunctionAttrs(Module &M, OptStats &Stats) {
  unsigned Changed = 0;
  auto addEnumAttr = [&](Function &F, Attribute::AttrKind Kind) {
    if (!F.hasFnAttribute(Kind)) {
      F.addFnAttr(Kind);
      Stats.AttrsApplied++;
      Changed++;
    }
  };
  auto addStrAttr = [&](Function &F, StringRef Key) {
    if (!F.hasFnAttribute(Key)) {
      F.addFnAttr(Key);
      Stats.AttrsApplied++;
      Changed++;
    }
  };

  for (Function &F : M) {
    if (F.isIntrinsic() || F.isVarArg()) continue;
    StringRef Name = F.getName();
    if (isNoFreeVoidBarrierSlowPath(Name)) {
      addEnumAttr(F, Attribute::Cold);
      addEnumAttr(F, Attribute::NoUnwind);
      addEnumAttr(F, Attribute::NoFree);
      addEnumAttr(F, Attribute::WillReturn);
      addStrAttr(F, "gc-leaf-function");
    } else if (isSatbVoidBarrierSlowPath(Name) || isLvbBarrierSlowPath(Name)) {
      addEnumAttr(F, Attribute::Cold);
      addEnumAttr(F, Attribute::NoUnwind);
      addEnumAttr(F, Attribute::WillReturn);
      addStrAttr(F, "gc-leaf-function");
    } else if (isNoFreeLeafBarrierHelper(Name)) {
      addEnumAttr(F, Attribute::NoUnwind);
      addEnumAttr(F, Attribute::NoFree);
      addEnumAttr(F, Attribute::WillReturn);
      addStrAttr(F, "gc-leaf-function");
    } else if (isLeafBarrierHelperMayFree(Name)) {
      addEnumAttr(F, Attribute::NoUnwind);
      addEnumAttr(F, Attribute::WillReturn);
      addStrAttr(F, "gc-leaf-function");
    }
  }
  return Changed;
}

struct HelixOptimizerPass : public PassInfoMixin<HelixOptimizerPass> {
  PreservedAnalyses run(Module &M, ModuleAnalysisManager &MAM) {
    OptStats Stats;
    unsigned TotalChanged = 0;
    auto &FAM =
        MAM.getResult<FunctionAnalysisManagerModuleProxy>(M).getManager();

    TotalChanged += applyBarrierFunctionAttrs(M, Stats);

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
             << " state_cse_merge=" << Stats.StateLoadsCSEdMerge
             << " relocs=" << Stats.RelocsSeen
             << " dead_relocs_pruned=" << Stats.DeadRelocsPruned
             << " dead_gclive_nulled=" << Stats.DeadGCLiveNulled
             << " satb_total=" << Stats.SatbTotal
             << " satb_elided_fresh=" << Stats.SatbElidedFresh
             << " satb_elided_nonheap=" << Stats.SatbElidedNonHeap
             << " satb_skipped_atomic=" << Stats.SatbSkippedAtomic
             << " satb_skipped_safepoint=" << Stats.SatbSkippedSafepoint
             << " satb_skipped_prior_store=" << Stats.SatbSkippedPriorStore
             << " satb_elided_direct=" << Stats.SatbElidedDirect
             << " card_elided_null=" << Stats.CardElidedNull
             << " card_elided_fast_null=" << Stats.CardElidedFastNull
             << " card_elided_fresh=" << Stats.CardElidedFresh
             << " card_elided_nonheap=" << Stats.CardElidedNonHeap
             << " attrs_applied=" << Stats.AttrsApplied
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

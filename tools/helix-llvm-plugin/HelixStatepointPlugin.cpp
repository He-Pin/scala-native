// SPDX-License-Identifier: Apache-2.0
//
// Copyright 2026 Scala Native Contributors
//
// Post-optimization statepoint lowering LLVM pass plugin for Helix GC
// (`GC_HELIX_POST_OPT_SP=1`). Kept strictly separate from `HelixOptimizer.cpp`
// so correctness invariants remain isolated from optional optimizations.

#include "HelixAddressBits.h"
#include "HelixAllocInline.h"
#include "HelixBarrierLoops.h"
#include "HelixChunkLatch.h"
#include "HelixDecodeFold.h"
#include "HelixFreshObjects.h"
#include "HelixImplicitNull.h"
#include "HelixLlvmCompat.h"
#include "HelixNativeEntry.h"
#include "HelixPins.h"
#include "HelixRangeChecks.h"
#include "HelixRootCheck.h"
#include "HelixSlotRoots.h"
#include "HelixStackMapPrinter.h"
#include "HelixStackSlots.h"

#include "llvm/ADT/DenseMap.h"
#include "llvm/ADT/DenseSet.h"
#include "llvm/ADT/MapVector.h"
#include "llvm/ADT/STLExtras.h"
#include "llvm/ADT/SmallPtrSet.h"
#include "llvm/ADT/SmallVector.h"
#include "llvm/ADT/StringRef.h"
#include "llvm/Analysis/LoopInfo.h"
#include "llvm/Analysis/ScalarEvolution.h"
#include "llvm/IR/Attributes.h"
#include "llvm/IR/BasicBlock.h"
#include "llvm/IR/CFG.h"
#include "llvm/IR/Constants.h"
#include "llvm/IR/DerivedTypes.h"
#include "llvm/IR/Dominators.h"
#include "llvm/IR/Function.h"
#include "llvm/IR/IRBuilder.h"
#include "llvm/IR/InlineAsm.h"
#include "llvm/IR/InstIterator.h"
#include "llvm/IR/Instructions.h"
#include "llvm/IR/IntrinsicInst.h"
#include "llvm/IR/Intrinsics.h"
#include "llvm/IR/MDBuilder.h"
#include "llvm/IR/Module.h"
#include "llvm/IR/Operator.h"
#include "llvm/IR/Statepoint.h"
#include "llvm/IR/Value.h"
#include "llvm/IR/Verifier.h"
#include "llvm/Passes/PassBuilder.h"
#include "llvm/Support/ErrorHandling.h"
#include "llvm/Support/raw_ostream.h"
#include "llvm/Transforms/InstCombine/InstCombine.h"
#include "llvm/Transforms/Scalar/CorrelatedValuePropagation.h"
#include "llvm/Transforms/Scalar/EarlyCSE.h"
#include "llvm/Transforms/Scalar/GVN.h"
#include "llvm/Transforms/Scalar/IndVarSimplify.h"
#include "llvm/Transforms/Scalar/LICM.h"
#include "llvm/Transforms/Scalar/LoopPassManager.h"
#include "llvm/Transforms/Scalar/LoopRotation.h"
#include "llvm/Transforms/Scalar/SimplifyCFG.h"
#include "llvm/Transforms/Utils/BasicBlockUtils.h"
#include "llvm/Transforms/Utils/Cloning.h"
#include "llvm/Transforms/Utils/LCSSA.h"
#include "llvm/Transforms/Utils/LoopSimplify.h"
#include "llvm/Transforms/Utils/PromoteMemToReg.h"
#include "llvm/Transforms/Utils/SSAUpdater.h"

#include <algorithm>
#include <atomic>
#include <cstdlib>
#include <cstring>
#include <functional>

using namespace llvm;

namespace {

// 32-bit safe statepoint ID ("SNGC" = 1397638979 < INT32_MAX).
// See upstream LLVM fix: https://github.com/llvm/llvm-project/pull/85908
// (Avoids signed 32-bit overflow/truncation of statepoint IDs in backends and
// stackmap consumers when IDs exceed INT32_MAX, e.g. 2882400000.)
static constexpr uint64_t kStatepointID = 0x534E4743ULL;

// High register pressure note (future tuning knob for LLVM codegen):
// See upstream LLVM PR: https://github.com/llvm/llvm-project/pull/235107
// (restrict-statepoint-remat: limits statepoint rematerialization under high
// register pressure to avoid excessive spilling or regalloc regressions.)

// Future SIMD / vector GC pointer note:
// When extending this pass from scalar ptr addrspace(1) to vector GC pointers,
// carefully handle shufflevector poison masks and operand-index mapping per:
//   - https://github.com/llvm/llvm-project/pull/255413
//   - https://github.com/llvm/llvm-project/pull/254433
//   - https://github.com/llvm/llvm-project/pull/254277
//   - https://github.com/llvm/llvm-project/pull/254279

using helix::getIntrinsicDecl;

static bool statsEnabled() {
  static bool Enabled = []() {
    const char *Env = std::getenv("HELIX_SP_PLUGIN_STATS");
    return Env && (std::strcmp(Env, "1") == 0 || std::strcmp(Env, "true") == 0);
  }();
  return Enabled;
}

static bool debugNonDomEnabled() {
  static bool Enabled = []() {
    const char *Env = std::getenv("HELIX_SP_PLUGIN_DEBUG_DOM");
    return Env && (std::strcmp(Env, "1") == 0 || std::strcmp(Env, "true") == 0);
  }();
  return Enabled;
}

static bool isGCPtrType(Type *Ty) {
  auto *PT = dyn_cast<PointerType>(Ty);
  return PT && PT->getAddressSpace() == 1;
}

static bool isKnownSafepointFreeName(StringRef Name) {
  if (Name.starts_with("llvm.")) return true;
  if (Name.starts_with("scalanative_GC_helix_load_barrier")) return true;
  if (Name.starts_with("scalanative_GC_helix_satb_")) return true;
  if (Name.starts_with("scalanative_GC_helix_card_")) return true;
  if (Name.starts_with("scalanative_GC_helix_weak_ref_")) return true;
  if (Name == "scalanative_GC_helix_load_ref_compressed_cold" ||
      Name == "scalanative_GC_helix_store_ref_compressed_cold") {
    return true;
  }
  if (Name.starts_with("scalanative_atomic_")) return true;
  // Offheap compressed-reference table lookups never poll or collect; they are
  // also the only calls inside the late compressed-reference helpers below.
  if (Name == "scalanative_GC_helix_compress_offheap" ||
      Name == "scalanative_GC_helix_decompress_offheap") {
    return true;
  }
  if (Name == "scalanative_GC_helix_pin" ||
      Name == "scalanative_GC_helix_pin_raw_ptr" ||
      Name == "scalanative_GC_helix_identity_hash_code" ||
      Name == "scalanative_GC_helix_atomic_cas_intptr" ||
      Name == "scalanative_GC_helix_atomic_load_ref" ||
      Name == "scalanative_GC_helix_atomic_store_ref" ||
      Name == "scalanative_GC_helix_atomic_exchange_ref" ||
      Name == "scalanative_GC_helix_atomic_cas_ref" ||
      Name == "scalanative_currentThread" ||
      Name == "scalanative_currentThreadInfo" ||
      Name == "scalanative_currentNativeThread" ||
      Name == "scalanative_currentLockStack" ||
      Name == "scalanative_setCurrentLockStack" ||
      Name == "scalanative_currentOSThreadId" ||
      Name == "scalanative_assignCurrentThread" ||
      Name == "scalanative_is_static_object" || Name == "scalanative_errno" ||
      Name == "scalanative_set_errno" ||
      Name == "scalanative_StackOverflowGuards_check" ||
      Name == "scalanative_take_current_exception" ||
      Name == "scalanative_helix_push_stack_roots" ||
      Name == "scalanative_helix_pop_stack_roots" || Name == "memcpy" ||
      Name == "memmove" || Name == "memset" || Name == "memcmp" ||
      Name == "strlen" || Name == "strcmp" || Name == "strncmp" ||
      Name == "snprintf" || Name == "sscanf" || Name == "sprintf") {
    return true;
  }
  return false;
}

// Late compressed-reference helpers (off with `GC_HELIX_LATE_COMPRESSED_REFS=0`).
//
// The Scala backend emits compressed decode (`i32 -> ptr addrspace(1)`) and
// encode (`ptr addrspace(1) -> i32`) at safepoint-crossing sites as calls to
// small `noinline` helper definitions carrying one of these string attributes,
// instead of inline arithmetic guarded by `GCHelixPinRefReg`. The helpers stay
// opaque through the optimizer; this plugin repairs, verifies and inlines them
// right before statepoint insertion (see `lowerLateCompressedRefs`).
static constexpr const char *kLateDecodeAttr = helix::kLateDecodeAttr;
static constexpr const char *kLateEncodeAttr = helix::kLateEncodeAttr;

static bool isLateHelper(const Function *Callee) {
  return Callee && (Callee->hasFnAttribute(kLateDecodeAttr) ||
                    Callee->hasFnAttribute(kLateEncodeAttr));
}

static bool isSafepointCall(const CallBase &CB) {
  if (CB.isInlineAsm()) return false;
  if (CB.hasFnAttr("gc-leaf-function")) return false;
  // Also when the call and the declaration disagree on the type.
  if (const auto *Callee = dyn_cast<Function>(CB.getCalledOperand())) {
    if (Callee->isIntrinsic()) return false;
    if (isLateHelper(Callee)) return false;
    if (Callee->hasFnAttribute("gc-leaf-function")) return false;
    if (isKnownSafepointFreeName(Callee->getName())) return false;
  }
  if (isa<GCStatepointInst>(&CB)) return false;
  if (isa<IntrinsicInst>(&CB)) return false;
  return true;
}

// Filter truly non-GC / non-relocatable pointer origins from gc-live and
// gc.relocate (constants, null, undef, poison, global values, static allocas,
// constant inttoptr).
// See upstream LLVM PRs:
//   - https://github.com/llvm/llvm-project/pull/222894
//   - https://github.com/llvm/llvm-project/pull/119682
static bool isNonGCValue(const Value *V) {
  if (!V || !isGCPtrType(V->getType())) return true;
  if (isa<ConstantPointerNull>(V) || isa<UndefValue>(V) ||
      isa<PoisonValue>(V) || isa<GlobalValue>(V)) {
    return true;
  }
  if (const auto *CE = dyn_cast<ConstantExpr>(V)) {
    unsigned Op = CE->getOpcode();
    if (Op == Instruction::AddrSpaceCast || Op == Instruction::BitCast ||
        Op == Instruction::GetElementPtr) {
      return isNonGCValue(CE->getOperand(0));
    }
    if (Op == Instruction::IntToPtr) return true;
    return true;
  }
  if (const auto *I2P = dyn_cast<IntToPtrInst>(V)) {
    if (isa<Constant>(I2P->getOperand(0))) return true;
  }
  if (const auto *ASC = dyn_cast<AddrSpaceCastInst>(V)) {
    const Value *Src = ASC->getPointerOperand()->stripPointerCasts();
    if (isa<AllocaInst>(Src) || isa<GlobalValue>(Src) || isa<Constant>(Src)) {
      return true;
    }
    if (const auto *I2P = dyn_cast<IntToPtrInst>(Src)) {
      if (isa<Constant>(I2P->getOperand(0))) return true;
    }
    if (const auto *CE = dyn_cast<ConstantExpr>(Src)) {
      if (CE->getOpcode() == Instruction::IntToPtr) return true;
    }
  }
  if (const auto *BC = dyn_cast<BitCastInst>(V)) {
    return isNonGCValue(BC->getOperand(0));
  }
  if (const auto *GEP = dyn_cast<GetElementPtrInst>(V)) {
    return isNonGCValue(GEP->getPointerOperand());
  }
  return false;
}

struct HelixStatepointStats {
  unsigned FunctionsProcessed = 0;
  unsigned FunctionsSkippedNoGC = 0;
  unsigned FunctionsSkippedSharedLP = 0;
  unsigned FunctionsNoSafepoints = 0;
  unsigned SharedLPsSplit = 0;
  unsigned StatepointsEmitted = 0;
  unsigned RelocatesEmitted = 0;
  unsigned UnwindRelocsEmitted = 0;
  unsigned UnwindLPSkippedUsed = 0;
  unsigned DeadRelocsPruned = 0;
  unsigned LeafCallsSkipped = 0;
  unsigned VarargThunksEmitted = 0;
  unsigned CalleeAddrSpaceFixed = 0;
  unsigned NonDomLiveFiltered = 0;
  unsigned NonDomBaseFallback = 0;
  unsigned AllocasPromoted = 0;
  unsigned UndefinedRefsCleared = 0;
  unsigned AddressBitsRecomputed = 0;
  unsigned AddressBitsSplit = 0;
  unsigned AddressBitsMerged = 0;
  uint64_t StackSlotWords = 0;
  unsigned RawArgPins = 0;
  unsigned RawArgPinsSkipped = 0;
  unsigned LiveRawPins = 0;
  unsigned LateDecodes = 0;
  unsigned LateEncodes = 0;
  unsigned LateDecodesRepaired = 0;
  unsigned LateEncodesRepaired = 0;
  unsigned LateRoundTripsFolded = 0;
  unsigned LateHelpersInlined = 0;
  unsigned LateHelperCallsLeft = 0;
  unsigned LateCseFunctions = 0;
  unsigned PollsInlined = 0;
  unsigned AllocsInlined = 0;
  unsigned ChunkLatches = 0;
};

// Base pointer derivation with conflict propagation across PHI/Select cycles
// and atomicrmw xchg awareness.
// See upstream LLVM PRs:
//   - https://github.com/llvm/llvm-project/pull/97280 (atomicrmw xchg handling)
//   - https://github.com/llvm/llvm-project/pull/75826 (base-pointer conflict propagation)
//   - https://github.com/llvm/llvm-project/pull/69795 (conflict fixpoint correctness)
//   - https://github.com/llvm/llvm-project/pull/71201 (pointer/vector width assert guard)
using BaseCallMemoMap =
    DenseMap<Value *, std::pair<Value *, SmallVector<Instruction *, 4>>>;

// Check whether any PHI/Select node reachable from Root depends on a derived
// pointer (GEP/BitCast/GC AddrSpaceCast or an already-cached derived value).
// If not, every PHI/Select in the visited subgraph is provably its own base.
static bool markPureBaseSubgraph(Value *Root, DenseMap<Value *, Value *> &Cache,
                                 DenseSet<Value *> &KnownNonPure) {
  if (KnownNonPure.count(Root)) return false;
  SmallVector<Value *, 16> Worklist;
  SmallVector<Value *, 16> SubgraphNodes;
  DenseSet<Value *> Seen;
  DenseMap<Value *, Value *> Parent;
  auto markNonPurePath = [&](Value *Leaf) {
    Value *P = Leaf;
    while (P) {
      bool Inserted = KnownNonPure.insert(P).second;
      if (!Inserted && P != Leaf) break;
      auto PIt = Parent.find(P);
      P = (PIt != Parent.end()) ? PIt->second : nullptr;
    }
  };
  Worklist.push_back(Root);
  Seen.insert(Root);
  while (!Worklist.empty()) {
    Value *Cur = Worklist.pop_back_val();
    if (!Cur || isNonGCValue(Cur)) continue;
    if (KnownNonPure.count(Cur)) {
      markNonPurePath(Cur);
      return false;
    }
    auto It = Cache.find(Cur);
    if (It != Cache.end()) {
      if (It->second != Cur) {
        markNonPurePath(Cur);
        return false;
      }
      continue;
    }
    if (isa<GetElementPtrInst>(Cur) || isa<BitCastInst>(Cur) ||
        isa<FreezeInst>(Cur)) {
      markNonPurePath(Cur);
      return false;
    }
    if (auto *ASC = dyn_cast<AddrSpaceCastInst>(Cur)) {
      if (isGCPtrType(ASC->getPointerOperand()->getType())) {
        markNonPurePath(Cur);
        return false;
      }
      continue;
    }
    if (auto *PN = dyn_cast<PHINode>(Cur)) {
      SubgraphNodes.push_back(PN);
      for (Value *Inc : PN->incoming_values()) {
        if (Seen.insert(Inc).second) {
          Parent[Inc] = Cur;
          Worklist.push_back(Inc);
        }
      }
    } else if (auto *SI = dyn_cast<SelectInst>(Cur)) {
      SubgraphNodes.push_back(SI);
      Value *TV = SI->getTrueValue();
      if (Seen.insert(TV).second) {
        Parent[TV] = Cur;
        Worklist.push_back(TV);
      }
      Value *FV = SI->getFalseValue();
      if (Seen.insert(FV).second) {
        Parent[FV] = Cur;
        Worklist.push_back(FV);
      }
    }
    // Argument, Load, CallBase, AtomicRMWInst, ExtractValue, etc. are bases.
  }
  for (Value *Node : SubgraphNodes) {
    Cache[Node] = Node;
  }
  return true;
}

// The base PHI and select nodes that were added to a function, each with the
// node whose base it is. Every one of them is a GC pointer that the collector
// moves like any other, also those that only another base node reads.
using BaseNodeList = SmallVector<std::pair<Instruction *, Instruction *>, 8>;

// What one resolveBasePointer() call learns under the assumption that the
// nodes it is still working on have the base nodes made for them. A base node
// that turns out to equal the original is not deleted before the call ends,
// because a memo may still name it; `Folded` says what to read instead.
struct BaseCallState {
  DenseMap<Instruction *, Instruction *> Placeholders;
  BaseCallMemoMap Memo;
  DenseMap<Value *, Value *> Folded;
  BaseNodeList &Nodes;

  explicit BaseCallState(BaseNodeList &Nodes) : Nodes(Nodes) {}

  Value *current(Value *Base) const {
    auto It = Folded.find(Base);
    return It != Folded.end() ? It->second : Base;
  }
};

static Value *resolveBasePointerImpl(Value *V,
                                     DenseMap<Value *, Value *> &Cache,
                                     DenseSet<Value *> &KnownNonPure,
                                     DenseSet<Value *> &Visiting,
                                     BaseCallState &Call,
                                     SmallPtrSetImpl<Instruction *> &OpenDeps,
                                     bool KeepNonGC) {
  if (!V) return nullptr;
  if (isNonGCValue(V)) return KeepNonGC ? V : nullptr;
  auto It = Cache.find(V);
  if (It != Cache.end()) return It->second;
  if (auto *I = dyn_cast<Instruction>(V)) {
    auto PIt = Call.Placeholders.find(I);
    if (PIt != Call.Placeholders.end()) {
      OpenDeps.insert(I);
      return PIt->second;
    }
  }
  auto MIt = Call.Memo.find(V);
  if (MIt != Call.Memo.end()) {
    for (Instruction *Dep : MIt->second.second) {
      if (Call.Placeholders.count(Dep)) OpenDeps.insert(Dep);
    }
    return Call.current(MIt->second.first);
  }
  if (!Visiting.insert(V).second) {
    // A loop came back to a value derived from a PHI node or select that is
    // still open, before it came to that node: its base is the node's.
    SmallPtrSet<Value *, 4> Seen;
    for (Value *Cur = V; Cur && Seen.insert(Cur).second;) {
      auto *I = dyn_cast<Instruction>(Cur);
      auto PIt = Call.Placeholders.find(I);
      if (PIt != Call.Placeholders.end()) {
        OpenDeps.insert(I);
        return PIt->second;
      }
      if (auto *GEP = dyn_cast<GetElementPtrInst>(Cur)) {
        Cur = GEP->getPointerOperand();
      } else if (isa<BitCastInst>(Cur) || isa<AddrSpaceCastInst>(Cur) ||
                 isa<FreezeInst>(Cur)) {
        Cur = I->getOperand(0);
      } else {
        break;
      }
    }
    // Unreachable code can have a cycle without such a node.
    return V;
  }

  SmallPtrSet<Instruction *, 4> LocalDeps;
  Value *Base = V;
  if (auto *GEP = dyn_cast<GetElementPtrInst>(V)) {
    Base = resolveBasePointerImpl(GEP->getPointerOperand(), Cache, KnownNonPure,
                                  Visiting, Call, LocalDeps, KeepNonGC);
  } else if (isa<BitCastInst>(V) || isa<FreezeInst>(V)) {
    Base = resolveBasePointerImpl(cast<Instruction>(V)->getOperand(0), Cache,
                                  KnownNonPure, Visiting, Call, LocalDeps,
                                  KeepNonGC);
  } else if (auto *ASC = dyn_cast<AddrSpaceCastInst>(V)) {
    Value *Src = ASC->getPointerOperand();
    if (isGCPtrType(Src->getType())) {
      Base = resolveBasePointerImpl(Src, Cache, KnownNonPure, Visiting, Call,
                                    LocalDeps, KeepNonGC);
    } else {
      // C extern returning ptr (addrspace 0) cast to ptr addrspace(1):
      // treat the cast itself as a valid base pointer rather than fabricating
      // a bogus statepoint base operand.
      Base = ASC;
    }
  } else if (auto *RMW = dyn_cast<AtomicRMWInst>(V)) {
    // PR #97280: atomicrmw xchg returns the previously stored pointer value
    // (a fresh loaded heap object base, NOT the address operand).
    (void)RMW;
    Base = V;
  } else if (auto *PN = dyn_cast<PHINode>(V)) {
    // Short-circuit pure base PHI/Select cycles without creating shadow PHIs.
    if (Call.Placeholders.empty() &&
        markPureBaseSubgraph(PN, Cache, KnownNonPure)) {
      Visiting.erase(V);
      return PN;
    }
    // Follow upstream RewriteStatepointsForGC.cpp::findBasePointer semantics:
    // never skip null, constant, or global-object branches. If every incoming
    // value is already a base (including null/@Global), return PN itself as
    // its own base. If any incoming value is derived (including derived
    // self-cycles like gep(%P, 8)), synthesize a shadow base PHINode carrying
    // each incoming value's true base.
    const unsigned N = PN->getNumIncomingValues();
    PHINode *ShadowPN = PHINode::Create(PN->getType(), N,
                                        PN->getName() + ".base", PN);
    Call.Placeholders[PN] = ShadowPN;
    SmallVector<Value *, 8> IncBases;
    IncBases.reserve(N);
    bool AnyDerived = false;
    for (unsigned i = 0; i < N; ++i) {
      Value *Inc = PN->getIncomingValue(i);
      Value *IncBase = nullptr;
      if (isNonGCValue(Inc)) {
        IncBase = Inc;
      } else {
        IncBase = resolveBasePointerImpl(Inc, Cache, KnownNonPure, Visiting,
                                         Call, LocalDeps,
                                         /*KeepNonGC=*/true);
        if (!IncBase) IncBase = Inc;
      }
      // Only suppress direct self-edges (Inc == PN). Derived self-cycles such
      // as gep(%P, 8) resolve to ShadowPN != Inc and MUST set AnyDerived so
      // the interior pointer is never treated as its own GC base.
      if (Inc != PN && IncBase != Inc) {
        AnyDerived = true;
      }
      IncBases.push_back(IncBase);
    }
    Call.Placeholders.erase(PN);
    LocalDeps.erase(PN);
    if (!AnyDerived) {
      ShadowPN->replaceAllUsesWith(PN);
      Call.Folded[ShadowPN] = PN;
      Base = PN;
    } else {
      for (unsigned i = 0; i < N; ++i) {
        Value *BVal = IncBases[i];
        if (PN->getIncomingValue(i) == PN) BVal = ShadowPN;
        ShadowPN->addIncoming(BVal, PN->getIncomingBlock(i));
      }
      // Synthesized shadow base PHIs are bases by construction; never
      // re-resolve them into nested `.base.base` PHIs.
      Cache[ShadowPN] = ShadowPN;
      Call.Nodes.push_back({ShadowPN, PN});
      Base = ShadowPN;
    }
  } else if (auto *SI = dyn_cast<SelectInst>(V)) {
    // Short-circuit pure base Select/PHI subgraphs without shadow selects.
    if (Call.Placeholders.empty() &&
        markPureBaseSubgraph(SI, Cache, KnownNonPure)) {
      Visiting.erase(V);
      return SI;
    }
    // Follow upstream RewriteStatepointsForGC.cpp::findBasePointer semantics:
    // preserve null/constant/global branches. Use a placeholder so mixed
    // SelectInst cycles (e.g. in unreachable IR) never bypass cycle tracking
    // or cache an incomplete base.
    Value *PlaceholderVal = PoisonValue::get(SI->getType());
    auto *ShadowSI = SelectInst::Create(SI->getCondition(), PlaceholderVal,
                                        PlaceholderVal,
                                        SI->getName() + ".base", SI);
    Call.Placeholders[SI] = ShadowSI;
    Value *TV = SI->getTrueValue();
    Value *FV = SI->getFalseValue();
    Value *TB = isNonGCValue(TV)
                    ? TV
                    : resolveBasePointerImpl(TV, Cache, KnownNonPure, Visiting,
                                             Call, LocalDeps,
                                             /*KeepNonGC=*/true);
    Value *FB = isNonGCValue(FV)
                    ? FV
                    : resolveBasePointerImpl(FV, Cache, KnownNonPure, Visiting,
                                             Call, LocalDeps,
                                             /*KeepNonGC=*/true);
    Call.Placeholders.erase(SI);
    LocalDeps.erase(SI);
    if (!TB) TB = TV;
    if (!FB) FB = FV;
    bool AnyDerived = (TV != SI && TB != TV) || (FV != SI && FB != FV);
    if (!AnyDerived) {
      ShadowSI->replaceAllUsesWith(SI);
      Call.Folded[ShadowSI] = SI;
      Base = SI;
    } else {
      ShadowSI->setOperand(1, TV == SI ? ShadowSI : TB);
      ShadowSI->setOperand(2, FV == SI ? ShadowSI : FB);
      // Synthesized shadow base selects are bases by construction.
      Cache[ShadowSI] = ShadowSI;
      Call.Nodes.push_back({ShadowSI, SI});
      Base = ShadowSI;
    }
  } else {
    // Argument, Load, CallBase, ExtractValue, etc.
    Base = V;
  }

  Visiting.erase(V);
  // Cache immediately whenever the result does not depend on any still-open
  // outer PHI/Select placeholder; otherwise memoize for this call together
  // with its exact open placeholder dependencies.
  if (LocalDeps.empty()) {
    Cache[V] = Base;
  } else {
    Call.Memo[V] = {Base, SmallVector<Instruction *, 4>(LocalDeps.begin(),
                                                        LocalDeps.end())};
    OpenDeps.insert(LocalDeps.begin(), LocalDeps.end());
  }
  return Base;
}

static Value *resolveBasePointer(Value *V, DenseMap<Value *, Value *> &Cache,
                                 DenseSet<Value *> &KnownNonPure,
                                 BaseNodeList &Nodes) {
  // A constant or a value seen before, which is nearly every call.
  if (auto It = Cache.find(V); It != Cache.end()) return It->second;
  DenseSet<Value *> Visiting;
  BaseCallState Call(Nodes);
  SmallPtrSet<Instruction *, 4> OpenDeps;
  Value *Base = resolveBasePointerImpl(V, Cache, KnownNonPure, Visiting, Call,
                                       OpenDeps, /*KeepNonGC=*/false);
  // Nothing is open any more, so what was assumed on the way now holds. Keep
  // it: resolving one of these values again would add a second set of nodes.
  for (auto &Entry : Call.Memo) {
    Cache.try_emplace(Entry.first, Call.current(Entry.second.first));
  }
  for (auto &Entry : Call.Folded) {
    cast<Instruction>(Entry.first)->eraseFromParent();
  }
  return Base;
}

// Replace every base node that always holds the same pointer as the node it
// was made for. Assume that all of them do, and drop the assumption for a node
// as long as one of its inputs differs from the input of the original by more
// than an assumed pair; what is left holds by induction over the execution.
static void foldEqualBaseNodes(BaseNodeList &Nodes,
                               DenseMap<Value *, Value *> &Cache) {
  DenseMap<Value *, Value *> EqualTo;
  for (auto &[Node, Orig] : Nodes) EqualTo[Node] = Orig;
  auto same = [&](Value *Base, Value *Of) {
    return Base == Of || EqualTo.lookup(Base) == Of;
  };
  SmallVector<Instruction *, 8> Work;
  for (auto &Entry : Nodes) Work.push_back(Entry.first);
  while (!Work.empty()) {
    Instruction *Node = Work.pop_back_val();
    auto *Orig = cast_or_null<Instruction>(EqualTo.lookup(Node));
    if (!Orig) continue;
    bool Same = true;
    for (unsigned I = 0, E = Node->getNumOperands(); I != E && Same; ++I) {
      Same = same(Node->getOperand(I), Orig->getOperand(I));
    }
    if (Same) continue;
    EqualTo.erase(Node);
    for (User *U : Node->users()) {
      if (EqualTo.count(U)) Work.push_back(cast<Instruction>(U));
    }
  }
  if (EqualTo.empty()) return;
  for (auto &Entry : Cache) {
    if (Value *Orig = EqualTo.lookup(Entry.second)) Entry.second = Orig;
  }
  for (auto &Entry : EqualTo) {
    Cache.erase(Entry.first);
    Entry.first->replaceAllUsesWith(Entry.second);
  }
  erase_if(Nodes, [&](const std::pair<Instruction *, Instruction *> &P) {
    return EqualTo.count(P.first) != 0;
  });
  for (auto &Entry : EqualTo) {
    cast<Instruction>(Entry.first)->eraseFromParent();
  }
}

// Copy relevant call/return/param attributes onto the lowered statepoint call,
// stripping Attribute::Returned so LLVM's verifier & backend do not treat the
// token-returning statepoint as returning a callee parameter.
// See upstream LLVM PRs:
//   - https://github.com/llvm/llvm-project/pull/68475
//   - https://github.com/llvm/llvm-project/pull/237129
static bool isABIParamAttr(Attribute A) {
  if (A.isEnumAttribute()) {
    Attribute::AttrKind K = A.getKindAsEnum();
    return K == Attribute::ZExt || K == Attribute::SExt ||
           K == Attribute::InReg || K == Attribute::SwiftSelf ||
           K == Attribute::SwiftError;
  }
  if (A.isTypeAttribute()) {
    Attribute::AttrKind K = A.getKindAsEnum();
    return K == Attribute::ByVal || K == Attribute::StructRet ||
           K == Attribute::ByRef;
  }
  if (A.isIntAttribute()) {
    return A.getKindAsEnum() == Attribute::Alignment;
  }
  return false;
}

static bool isABIRetAttr(Attribute A) {
  if (!A.isEnumAttribute()) return false;
  Attribute::AttrKind K = A.getKindAsEnum();
  return K == Attribute::ZExt || K == Attribute::SExt ||
         K == Attribute::InReg;
}

struct VarArgThunkResult {
  Function *ThunkFn;
  FunctionType *ThunkFTy;
  bool IsIndirect;
};

// Outline a non-vararg, non-GC private thunk for a non-void vararg safepoint
// call. LLVM's verifier rejects gc.statepoint wrapping non-void vararg
// functions, and lying about the callee's FunctionType in elementtype(...)
// breaks target vararg ABIs (e.g. %al on x86_64 SysV, stack args on AArch64
// Darwin). The thunk preserves the exact variadic call ABI while allowing the
// GC caller to keep a valid gc.statepoint and stackmap across any blocking or
// callback-capable vararg call (such as syscall, fcntl, ioctl, open, or
// indirect variadic calls).
//
// For indirect callees, the callee pointer is appended as the last fixed
// parameter so original parameter indices (e.g. sret at arg 0) are preserved.
static VarArgThunkResult createVarArgThunk(Module &M, Function &Caller,
                                           CallBase *OrigCB,
                                           Value *OrigCallee,
                                           FunctionType *OrigFTy,
                                           unsigned &Counter) {
  // Refuse to outline calls with operand bundles (funclet/deopt/etc.) or
  // musttail semantics; dropping them silently would miscompile. Let LLVM's
  // verifier reject any unsupported non-void vararg statepoint instead.
  if (OrigCB->hasOperandBundles() || OrigCB->isMustTailCall()) {
    return {nullptr, nullptr, false};
  }

  // Refuse to outline calls with inalloca/preallocated parameters because
  // forwarding a function Argument with those attributes violates LLVM's
  // verifier rules.
  AttributeList OrigAttrs = OrigCB->getAttributes();
  for (unsigned i = 0, e = OrigCB->arg_size(); i < e; ++i) {
    AttributeSet ParamAttrs = OrigAttrs.getParamAttrs(i);
    if (ParamAttrs.hasAttribute(Attribute::InAlloca) ||
        ParamAttrs.hasAttribute(Attribute::Preallocated)) {
      return {nullptr, nullptr, false};
    }
  }

  LLVMContext &Ctx = M.getContext();
  Function *DirectCallee = dyn_cast<Function>(OrigCallee);
  bool IsIndirect = (DirectCallee == nullptr);

  SmallVector<Type *, 8> ParamTys;
  ParamTys.reserve(OrigCB->arg_size() + (IsIndirect ? 1 : 0));
  for (Value *A : OrigCB->args()) {
    ParamTys.push_back(A->getType());
  }
  if (IsIndirect) {
    ParamTys.push_back(OrigCallee->getType());
  }

  FunctionType *ThunkFTy =
      FunctionType::get(OrigCB->getType(), ParamTys, /*isVarArg=*/false);
  std::string ThunkName =
      ("__helix_vararg_thunk." + Twine(Counter++)).str();
  Function *ThunkFn = Function::Create(ThunkFTy, GlobalValue::PrivateLinkage,
                                       ThunkName, &M);
  ThunkFn->setCallingConv(OrigCB->getCallingConv());
  ThunkFn->addFnAttr(Attribute::NoInline);
  // Propagate unwind table and frame-pointer attributes from the caller so
  // exception unwinding and GC stack walking past the thunk remain sound.
  if (Caller.hasFnAttribute(Attribute::UWTable)) {
    ThunkFn->addFnAttr(Caller.getFnAttribute(Attribute::UWTable));
  }
  if (Caller.hasFnAttribute("frame-pointer")) {
    ThunkFn->addFnAttr(Caller.getFnAttribute("frame-pointer"));
  }

  BasicBlock *Entry = BasicBlock::Create(Ctx, "entry", ThunkFn);
  IRBuilder<> TB(Entry);

  SmallVector<Value *, 8> InnerArgs;
  InnerArgs.reserve(OrigCB->arg_size());
  for (unsigned i = 0, e = OrigCB->arg_size(); i < e; ++i) {
    InnerArgs.push_back(ThunkFn->getArg(i));
  }
  Value *InnerCallee =
      IsIndirect ? static_cast<Value *>(ThunkFn->getArg(OrigCB->arg_size()))
                 : static_cast<Value *>(DirectCallee);

  CallInst *InnerCall = TB.CreateCall(OrigFTy, InnerCallee, InnerArgs);
  InnerCall->setCallingConv(OrigCB->getCallingConv());

  // Copy ABI-required return and parameter attributes onto both the thunk
  // signature and the inner variadic call so register/stack lowering matches.
  for (Attribute A : OrigAttrs.getRetAttrs()) {
    if (isABIRetAttr(A)) {
      ThunkFn->addRetAttr(A);
      InnerCall->addRetAttr(A);
    }
  }
  for (unsigned i = 0, e = OrigCB->arg_size(); i < e; ++i) {
    AttributeSet ParamAttrs = OrigAttrs.getParamAttrs(i);
    for (Attribute A : ParamAttrs) {
      if (isABIParamAttr(A)) {
        ThunkFn->addParamAttr(i, A);
        InnerCall->addParamAttr(i, A);
      }
    }
  }

  TB.CreateRet(InnerCall);
  return {ThunkFn, ThunkFTy, IsIndirect};
}

static void copyStatepointAttrs(CallBase *StatepointCB, CallBase *OrigCB,
                                FunctionType *CalleeFTy, LLVMContext &Ctx) {
  StatepointCB->setCallingConv(OrigCB->getCallingConv());
  StatepointCB->addParamAttr(
      2, Attribute::get(Ctx, Attribute::ElementType, CalleeFTy));

  // Copy ONLY ABI-required argument attributes shifted by +5 (id,
  // numPatchBytes, callee, numCallArgs, flags precede the original call args),
  // stripping Attribute::Returned, NoAlias, Dereferenceable*, ReadOnly,
  // ReadNone, WriteOnly, NoFree, NoSync, and non-ABI optimization attrs so
  // LLVM's verifier & statepoint lowering do not miscompile the lowered call.
  AttributeList OrigAttrs = OrigCB->getAttributes();
  for (unsigned i = 0, e = OrigCB->arg_size(); i < e; ++i) {
    AttributeSet ParamAttrs = OrigAttrs.getParamAttrs(i);
    if (!ParamAttrs.hasAttributes()) continue;
    for (Attribute A : ParamAttrs) {
      if (isABIParamAttr(A) ||
          // Preserved on non-vararg calls; createVarArgThunk skips these.
          (A.isTypeAttribute() &&
           (A.getKindAsEnum() == Attribute::InAlloca ||
            A.getKindAsEnum() == Attribute::Preallocated))) {
        StatepointCB->addParamAttr(5 + i, A);
      }
    }
  }
}

// Split any landingpad basic block that has more than one predecessor so that
// every invoke safepoint owns a dedicated single-predecessor landingpad block.
// This eliminates skipped_shared_lp (F.clearGC()) completely.
static unsigned splitSharedLandingPads(Function &F) {
  LLVMContext &Ctx = F.getContext();
  SmallVector<BasicBlock *, 8> SharedLPs;
  for (BasicBlock &BB : F) {
    if (!BB.isLandingPad()) continue;
    if (pred_empty(&BB)) continue;
    // Note: getUniquePredecessor() returns nullptr when there are 2+ distinct
    // predecessors. Even if a single pred had duplicate edges, invoke cannot
    // target the same landingpad on both normal and unwind edges.
    if (!BB.getSinglePredecessor()) {
      SharedLPs.push_back(&BB);
    }
  }

  unsigned SplitCount = 0;
  for (BasicBlock *LP : SharedLPs) {
    LandingPadInst *LPI = LP->getLandingPadInst();
    if (!LPI) continue;

    SmallVector<BasicBlock *, 8> Preds;
    DenseSet<BasicBlock *> SeenPreds;
    for (BasicBlock *P : predecessors(LP)) {
      if (SeenPreds.insert(P).second) Preds.push_back(P);
    }
    if (Preds.size() <= 1) continue;

    // Split LP right after the landingpad instruction so LPBody contains the
    // exception handler body and receives the merged landingpad result.
    BasicBlock::iterator FirstNonLP = LP->getFirstInsertionPt();
    BasicBlock *LPBody =
        LP->splitBasicBlock(FirstNonLP, LP->getName() + ".lpbody");
    // An invoke at the end of the handler that unwinds to it again, as in a
    // loop, is in the new block now.
    std::replace(Preds.begin(), Preds.end(), LP, LPBody);

    // Move any existing PHINodes from LP into LPBody (before LPI's merge PHI).
    SmallVector<PHINode *, 4> OrigPhis;
    for (PHINode &PN : LP->phis()) {
      OrigPhis.push_back(&PN);
    }
    Instruction *BodyFirst = &LPBody->front();
    for (PHINode *PN : OrigPhis) {
      PN->moveBefore(BodyFirst);
    }

    // Create a merge PHI in LPBody only when LPI is used and not a token
    // (LLVM IR forbids PHINodes of type `token`).
    PHINode *LPPhi = nullptr;
    if (!LPI->getType()->isTokenTy() && !LPI->use_empty()) {
      LPPhi = PHINode::Create(LPI->getType(), Preds.size(),
                              LPI->getName() + ".merge", BodyFirst);
      LPI->replaceAllUsesWith(LPPhi);
    }

    // Clone the landingpad into a dedicated block for each predecessor invoke.
    for (BasicBlock *Pred : Preds) {
      BasicBlock *NewLP =
          BasicBlock::Create(Ctx, LP->getName() + ".split", &F, LPBody);
      LandingPadInst *NewLPI = cast<LandingPadInst>(LPI->clone());
      IRBuilder<> LPB(NewLP);
      LPB.Insert(NewLPI);
      LPB.CreateBr(LPBody);
      if (LPPhi) LPPhi->addIncoming(NewLPI, NewLP);

      // Update moved PHINodes to reference NewLP instead of Pred.
      for (PHINode *PN : OrigPhis) {
        int Idx = PN->getBasicBlockIndex(Pred);
        while (Idx >= 0) {
          PN->setIncomingBlock(static_cast<unsigned>(Idx), NewLP);
          Idx = PN->getBasicBlockIndex(Pred);
        }
      }

      Pred->getTerminator()->replaceSuccessorWith(LP, NewLP);
    }

    // Note: if any PHI in LP still references LP itself, fix it cleanly.
    // (Should never happen since LP is erased right after this.)
    if (std::getenv("HELIX_SP_DEBUG_SPLIT")) {
      errs() << "[HelixSP SplitLP] fn=" << F.getName()
             << " preds=" << Preds.size() << " origPhis=" << OrigPhis.size()
             << "\n";
    }

    // Original shared LP block is now dead.
    LP->eraseFromParent();
    SplitCount++;
  }
  return SplitCount;
}


// Rematerialize `addrspacecast ptr addrspace(1) %src to ptr` (and any GEP
// chain feeding it) right before each use so LLVM -O2 LICM/CSE cannot leave
// stale addrspace-0 derived pointers live across GC safepoints (which are
// invisible to `isGCPtrType` since their type is `ptr`, not `ptr addrspace(1)`).
// By cloning the cast right before each use, its source stays `ptr addrspace(1)`
// so backward liveness and SSAUpdater automatically relocate it across every
// safepoint (e.g. PrintStream.encoder$lzyINIT1's hoisted %8 field pointer).

// Promote `phi ptr` (addrspace 0) nodes whose incoming values are GC pointers
// cast via `addrspacecast ptr addrspace(1) %x to ptr` (plus null/undef/poison/
// globals/self-cycles) back into `phi ptr addrspace(1)`. Otherwise LLVM -O2
// leaves raw addrspace-0 derived pointers (e.g. Throwable$.exceptionWrapper,
// StackTrace$.currentRawStackTrace, enterMonitor/exitMonitor, ByteBuffer,
// String) invisible to liveness and GC relocation across safepoints.
static unsigned promoteRawAddrSpacePhis(Function &F) {
  Type *PtrAS1 = PointerType::get(F.getContext(), 1);
  unsigned Promoted = 0;
  bool Changed = true;
  while (Changed) {
    Changed = false;
    SmallVector<PHINode *, 8> ToPromote;
    for (BasicBlock &BB : F) {
      for (PHINode &PN : BB.phis()) {
        if (!PN.getType()->isPointerTy() ||
            PN.getType()->getPointerAddressSpace() != 0) {
          continue;
        }
        bool HasGCASC = false;
        bool AllOk = true;
        for (unsigned i = 0, e = PN.getNumIncomingValues(); i < e; ++i) {
          Value *Inc = PN.getIncomingValue(i);
          if (Inc == &PN) continue;
          if (auto *ASC = dyn_cast<AddrSpaceCastInst>(Inc)) {
            if (isGCPtrType(ASC->getSrcTy()) &&
                !isNonGCValue(ASC->getPointerOperand())) {
              HasGCASC = true;
              continue;
            }
          }
          if (isa<ConstantPointerNull>(Inc) || isa<UndefValue>(Inc) ||
              isa<PoisonValue>(Inc) || isa<GlobalValue>(Inc)) {
            continue;
          }
          AllOk = false;
          break;
        }
        if (HasGCASC && AllOk) {
          ToPromote.push_back(&PN);
        }
      }
    }
    for (PHINode *PN : ToPromote) {
      PHINode *AS1PN = PHINode::Create(PtrAS1, PN->getNumIncomingValues(),
                                       PN->getName() + ".as1", PN);
      for (unsigned i = 0, e = PN->getNumIncomingValues(); i < e; ++i) {
        Value *Inc = PN->getIncomingValue(i);
        BasicBlock *IncBB = PN->getIncomingBlock(i);
        if (Inc == PN) {
          AS1PN->addIncoming(AS1PN, IncBB);
        } else if (auto *ASC = dyn_cast<AddrSpaceCastInst>(Inc)) {
          AS1PN->addIncoming(ASC->getPointerOperand(), IncBB);
        } else {
          AS1PN->addIncoming(
              ConstantExpr::getAddrSpaceCast(cast<Constant>(Inc), PtrAS1),
              IncBB);
        }
      }
      Instruction *InsPt = &*PN->getParent()->getFirstInsertionPt();
      auto *BackCast = new AddrSpaceCastInst(AS1PN, PN->getType(),
                                             PN->getName() + ".raw", InsPt);
      PN->replaceAllUsesWith(BackCast);
      PN->eraseFromParent();
      Promoted++;
      Changed = true;
    }
  }
  return Promoted;
}

static bool isRawDerivedChainOp(const Instruction *I) {
  if (!I->getType()->isPointerTy() ||
      I->getType()->getPointerAddressSpace() != 0) {
    return false;
  }
  return isa<GetElementPtrInst>(I) || isa<BitCastInst>(I);
}

static Value *cloneRawChainBefore(AddrSpaceCastInst *ASC,
                                  Instruction *Leaf,
                                  Instruction *InsertPt,
                                  const DenseMap<Instruction *, Instruction *> &ParentOf) {
  // Build path from Leaf back to ASC.
  SmallVector<Instruction *, 8> Path;
  Instruction *Cur = Leaf;
  while (Cur && Cur != ASC) {
    Path.push_back(Cur);
    auto It = ParentOf.find(Cur);
    Cur = (It != ParentOf.end()) ? It->second : nullptr;
  }
  std::reverse(Path.begin(), Path.end());

  Value *SrcForClone = ASC->getPointerOperand();
  if (auto *SrcGEP = dyn_cast<GetElementPtrInst>(SrcForClone)) {
    Instruction *ClonedSrcGEP = SrcGEP->clone();
    ClonedSrcGEP->insertBefore(InsertPt);
    SrcForClone = ClonedSrcGEP;
  }
  Value *ClonedVal = new AddrSpaceCastInst(
      SrcForClone, ASC->getDestTy(), ASC->getName() + ".rm", InsertPt);
  for (Instruction *Step : Path) {
    Instruction *ClonedStep = Step->clone();
    ClonedStep->setOperand(0, ClonedVal);
    if (!Step->getName().empty()) {
      ClonedStep->setName(Step->getName() + ".rm");
    }
    ClonedStep->insertBefore(InsertPt);
    ClonedVal = ClonedStep;
  }
  return ClonedVal;
}

static void rematDerivedRawPtrs(Function &F) {
  SmallVector<AddrSpaceCastInst *, 16> Casts;
  // Single linear pass to collect candidate casts and per-BB safepoint prefix
  // counts (replaces the O(N^2) intra-block scan).
  DenseMap<const Instruction *, unsigned> SPCountBefore;
  for (BasicBlock &BB : F) {
    unsigned SPCount = 0;
    for (Instruction &I : BB) {
      SPCountBefore[&I] = SPCount;
      if (auto *ASC = dyn_cast<AddrSpaceCastInst>(&I)) {
        if (isGCPtrType(ASC->getSrcTy()) &&
            ASC->getDestTy()->isPointerTy() &&
            ASC->getDestTy()->getPointerAddressSpace() == 0 &&
            !isNonGCValue(ASC->getPointerOperand())) {
          Casts.push_back(ASC);
        }
      } else if (auto *CB = dyn_cast<CallBase>(&I)) {
        if (isSafepointCall(*CB)) {
          SPCount++;
        }
      }
    }
  }

  for (AddrSpaceCastInst *ASC : Casts) {
    unsigned ASCSPCount = SPCountBefore.lookup(ASC);

    // Walk transitive closure of addrspace(0) GEP / BitCast users with visited
    // set down to terminal memory/value uses (including unhoisted PHINodes).
    SmallVector<Instruction *, 16> Closure;
    SmallPtrSet<Instruction *, 16> Visited;
    DenseMap<Instruction *, Instruction *> ParentOf;
    Closure.push_back(ASC);
    Visited.insert(ASC);
    for (size_t i = 0; i < Closure.size(); ++i) {
      Instruction *Node = Closure[i];
      for (User *Usr : Node->users()) {
        auto *UI = dyn_cast<Instruction>(Usr);
        if (!UI || !isRawDerivedChainOp(UI)) continue;
        if (UI->getOperand(0) != Node) continue;
        if (Visited.insert(UI).second) {
          ParentOf[UI] = Node;
          Closure.push_back(UI);
        }
      }
    }

    // Collect terminal uses across the closure and rematerialize any use that
    // crosses a basic block boundary or safepoint (and per incoming edge for
    // unhoisted mixed addrspace(0) PHINode users).
    struct RematTarget {
      Instruction *Leaf;
      Use *U;
      Instruction *InsertPt;
      bool IsInvokeNormalEdge = false;
      BasicBlock *IncBB = nullptr;
      BasicBlock *DestBB = nullptr;
    };
    SmallVector<RematTarget, 16> Targets;
    for (Instruction *Node : Closure) {
      for (Use &U : Node->uses()) {
        auto *User = dyn_cast<Instruction>(U.getUser());
        if (!User || isa<LandingPadInst>(User)) continue;
        if (Visited.count(User)) continue; // Internal edge in closure.
        if (auto *PN = dyn_cast<PHINode>(User)) {
          BasicBlock *IncBB = PN->getIncomingBlock(U);
          if (!IncBB) continue;
          Instruction *Term = IncBB->getTerminator();
          if (auto *II = dyn_cast<InvokeInst>(Term)) {
            // Never insert a raw addrspace(0) chain before an invoke safepoint.
            // On the normal edge, split the edge and insert after the invoke;
            // on an unwind/landingpad edge, skip safely.
            BasicBlock *DestBB = PN->getParent();
            if (DestBB == II->getNormalDest() && !DestBB->isLandingPad()) {
              Targets.push_back({Node, &U, nullptr, true, IncBB, DestBB});
            }
            continue;
          }
          if (IncBB != ASC->getParent() ||
              SPCountBefore.lookup(Term) > ASCSPCount) {
            Targets.push_back({Node, &U, Term, false, nullptr, nullptr});
          }
          continue;
        }
        if (User->getParent() == ASC->getParent() &&
            SPCountBefore.lookup(User) <= ASCSPCount) {
          continue;
        }
        Targets.push_back({Node, &U, User, false, nullptr, nullptr});
      }
    }

    DenseMap<std::pair<BasicBlock *, BasicBlock *>, BasicBlock *> SplitEdges;
    // Several edges of a switch may lead from one block to a PHI node, which
    // has to get the same value from all of them.
    DenseMap<std::pair<PHINode *, BasicBlock *>, Value *> OfBlock;
    for (const RematTarget &T : Targets) {
      Instruction *InsertPt = T.InsertPt;
      if (T.IsInvokeNormalEdge) {
        auto Key = std::make_pair(T.IncBB, T.DestBB);
        auto SIt = SplitEdges.find(Key);
        BasicBlock *EdgeBB = nullptr;
        if (SIt != SplitEdges.end()) {
          EdgeBB = SIt->second;
        } else {
          EdgeBB = SplitEdge(T.IncBB, T.DestBB);
          if (EdgeBB) SplitEdges[Key] = EdgeBB;
        }
        if (!EdgeBB) continue;
        InsertPt = EdgeBB->getTerminator();
      }
      Value **Known = nullptr;
      if (auto *PN = dyn_cast<PHINode>(T.U->getUser())) {
        Known = &OfBlock[{PN, PN->getIncomingBlock(*T.U)}];
      }
      Value *Cloned = Known ? *Known : nullptr;
      if (!Cloned) {
        Cloned = cloneRawChainBefore(ASC, T.Leaf, InsertPt, ParentOf);
        if (Known) *Known = Cloned;
      }
      T.U->set(Cloned);
    }

    // Erase dead instructions in reverse BFS order.
    for (auto It = Closure.rbegin(), End = Closure.rend(); It != End; ++It) {
      if ((*It)->use_empty()) {
        (*It)->eraseFromParent();
      }
    }
  }
}

static constexpr const char *kHelixStateName = "scalanative_GC_helix_state";

// A load of a scalar from the runtime state record, which the code generator
// marks `!invariant.load` only for the fields that are written once at
// startup. The record is a global: no collection moves it, and no reference
// is read by such a load, so the mark stays true across safepoints.
static bool isRuntimeStateScalarLoad(const Instruction &I) {
  const auto *LI = dyn_cast<LoadInst>(&I);
  if (!LI || LI->getType()->isPtrOrPtrVectorTy()) return false;
  const auto *GV = dyn_cast<GlobalVariable>(
      LI->getPointerOperand()->stripInBoundsConstantOffsets());
  return GV && GV->getName() == kHelixStateName;
}

// Strip IR metadata/intrinsics invalidated by object relocation across
// safepoints, matching upstream RewriteStatepointsForGC.cpp
// stripNonValidDataFromBody (L2843-L2945):
//   - Drop invariant.load / invariant.group metadata on instructions, except
//     `!invariant.load` on scalar loads from the runtime state record.
//   - Replace llvm.invariant.start.* calls with poison and erase them.
static void stripNonValidDataFromBody(Function &F) {
  SmallVector<CallInst *, 8> InvStarts;
  for (BasicBlock &BB : F) {
    for (Instruction &I : BB) {
      if (I.hasMetadataOtherThanDebugLoc()) {
        if (I.getMetadata(LLVMContext::MD_invariant_load) &&
            !isRuntimeStateScalarLoad(I)) {
          I.setMetadata(LLVMContext::MD_invariant_load, nullptr);
        }
        if (I.getMetadata(LLVMContext::MD_invariant_group)) {
          I.setMetadata(LLVMContext::MD_invariant_group, nullptr);
        }
      }
      if (auto *II = dyn_cast<IntrinsicInst>(&I)) {
        if (II->getIntrinsicID() == Intrinsic::invariant_start) {
          InvStarts.push_back(II);
        }
      }
    }
  }
  for (CallInst *II : InvStarts) {
    if (!II->use_empty()) {
      II->replaceAllUsesWith(PoisonValue::get(II->getType()));
    }
    II->eraseFromParent();
  }
}

// ---------------------------------------------------------------------------
// Late compressed-reference lowering.
//
// Invariant established here, for every function with `gc "statepoint-example"`:
// no compressed (i32) reference is live across a safepoint. Only 64-bit
// `ptr addrspace(1)` values are, and those are relocated by the statepoint
// rewrite that follows. The stack map format therefore needs no narrow slots.
//
// The optimizer is free to move, merge or duplicate the opaque helper calls
// (they have no side effects). Whatever it did is repaired structurally:
//   * decode(E) where E's definition and the decode are separated by a
//     safepoint is re-materialized immediately after E's definition (through
//     PHI and select nodes), so the 64-bit pointer is what crosses;
//   * encode(P) whose result reaches a use across a safepoint is re-computed
//     immediately before that use from the (relocated) pointer; for a PHI node
//     of a landing pad block, whose unwind edges cannot hold code, it is
//     re-computed below the pad instead;
//   * decode(encode(P)) across a safepoint folds to P.
// Anything that cannot be repaired is a hard error rather than a miscompile.
// ---------------------------------------------------------------------------

static bool isLateDecodeCall(const Value *V) {
  const auto *CI = dyn_cast_or_null<CallInst>(V);
  if (!CI || CI->arg_size() != 1) return false;
  const Function *Callee = CI->getCalledFunction();
  return Callee && Callee->hasFnAttribute(kLateDecodeAttr);
}

static bool isLateEncodeCall(const Value *V) {
  const auto *CI = dyn_cast_or_null<CallInst>(V);
  if (!CI || CI->arg_size() != 1) return false;
  const Function *Callee = CI->getCalledFunction();
  return Callee && Callee->hasFnAttribute(kLateEncodeAttr);
}

// Integer-preserving operations a compressed value can flow through unchanged.
static bool isCompressedPassThroughCast(const Instruction *I) {
  return isa<TruncInst>(I) || isa<ZExtInst>(I) || isa<FreezeInst>(I) ||
         isa<ExtractValueInst>(I) || isa<BitCastInst>(I);
}

[[noreturn]] static void lateRefFatal(const Function &F, const Twine &Why) {
  report_fatal_error(Twine("HelixStatepointPlugin: function '") + F.getName() +
                     "': " + Why +
                     " (late compressed-reference lowering cannot keep a "
                     "compressed reference from crossing a safepoint)");
}

struct LateRefContext {
  Function &F;
  DenseMap<const BasicBlock *, bool> BlockHasSafepoint;
  // (helper, compressed value) -> materialized 64-bit pointer.
  DenseMap<std::pair<Function *, Value *>, Value *> Decoded;

  explicit LateRefContext(Function &Fn) : F(Fn) {}

  static bool rangeHasSafepoint(BasicBlock::const_iterator B,
                                BasicBlock::const_iterator E) {
    for (; B != E; ++B) {
      if (const auto *CB = dyn_cast<CallBase>(&*B)) {
        if (isSafepointCall(*CB)) return true;
      }
    }
    return false;
  }

  bool blockHasSafepoint(const BasicBlock *BB) {
    auto It = BlockHasSafepoint.find(BB);
    if (It != BlockHasSafepoint.end()) return It->second;
    bool R = rangeHasSafepoint(BB->begin(), BB->end());
    BlockHasSafepoint[BB] = R;
    return R;
  }

  // True when a safepoint may execute after `Def` is defined and before the
  // program point right before `UsePt` (or, with `ThroughTerminator`, right
  // after the terminator `UsePt`, which is where a PHI use on that edge reads).
  bool crossesSafepoint(const Value *Def, const Instruction *UsePt,
                        bool ThroughTerminator = false) {
    const BasicBlock *DefBB;
    BasicBlock::const_iterator DefIt;
    if (const auto *DefI = dyn_cast<Instruction>(Def)) {
      if (const auto *II = dyn_cast<InvokeInst>(DefI)) {
        DefBB = II->getNormalDest();
        DefIt = DefBB->begin();
      } else if (isa<PHINode>(DefI)) {
        DefBB = DefI->getParent();
        DefIt = DefBB->begin();
      } else {
        DefBB = DefI->getParent();
        DefIt = std::next(DefI->getIterator());
      }
    } else if (isa<Argument>(Def)) {
      DefBB = &F.getEntryBlock();
      DefIt = DefBB->begin();
    } else {
      // Constants never go stale: static and null encodings do not move.
      return false;
    }

    const BasicBlock *UseBB = UsePt->getParent();
    BasicBlock::const_iterator UseEnd =
        ThroughTerminator ? UseBB->end() : UsePt->getIterator();

    if (DefBB == UseBB) {
      // Dominance puts the definition first unless the value travels around a
      // loop back to its own block, which the walk below covers.
      bool DefFirst = true;
      if (const auto *DefI = dyn_cast<Instruction>(Def)) {
        if (!isa<PHINode>(DefI) && !isa<InvokeInst>(DefI) &&
            DefI->getParent() == UseBB && DefI != UsePt) {
          DefFirst = DefI->comesBefore(UsePt);
        }
      }
      if (DefFirst) return rangeHasSafepoint(DefIt, UseEnd);
    }

    if (rangeHasSafepoint(UseBB->begin(), UseEnd)) return true;
    SmallPtrSet<const BasicBlock *, 16> Seen;
    SmallVector<const BasicBlock *, 16> Work;
    for (const BasicBlock *P : predecessors(UseBB)) Work.push_back(P);
    while (!Work.empty()) {
      const BasicBlock *BB = Work.pop_back_val();
      if (!Seen.insert(BB).second) continue;
      if (BB == DefBB) {
        if (rangeHasSafepoint(DefIt, BB->end())) return true;
        continue;
      }
      if (blockHasSafepoint(BB)) return true;
      for (const BasicBlock *P : predecessors(BB)) Work.push_back(P);
    }
    return false;
  }

  // Whether compressed value `E`, read at `UsePt`, may be stale there: either it
  // crossed a safepoint itself or one of the values merged into it did.
  bool compressedMayBeStale(Value *E, Instruction *UsePt,
                            bool ThroughTerminator,
                            SmallPtrSetImpl<Value *> &Visited) {
    if (crossesSafepoint(E, UsePt, ThroughTerminator)) return true;
    if (!Visited.insert(E).second) return false;
    if (auto *PN = dyn_cast<PHINode>(E)) {
      for (unsigned i = 0, n = PN->getNumIncomingValues(); i != n; ++i) {
        if (compressedMayBeStale(PN->getIncomingValue(i),
                                 PN->getIncomingBlock(i)->getTerminator(),
                                 /*ThroughTerminator=*/true, Visited)) {
          return true;
        }
      }
    } else if (auto *SI = dyn_cast<SelectInst>(E)) {
      return compressedMayBeStale(SI->getTrueValue(), SI, false, Visited) ||
             compressedMayBeStale(SI->getFalseValue(), SI, false, Visited);
    } else if (auto *I = dyn_cast<Instruction>(E)) {
      if (isCompressedPassThroughCast(I)) {
        return compressedMayBeStale(I->getOperand(0), I, false, Visited);
      }
    }
    return false;
  }

  // First point at which a value is available.
  Instruction *insertPtAfterDef(Value *Def) {
    if (auto *II = dyn_cast<InvokeInst>(Def)) {
      BasicBlock *ND = II->getNormalDest();
      if (!ND->getSinglePredecessor()) {
        ND = SplitEdge(II->getParent(), ND);
        if (!ND) {
          lateRefFatal(F, "the normal edge of an invoke that defines a "
                          "compressed reference cannot be split");
        }
        BlockHasSafepoint.clear();
      }
      return &*ND->getFirstInsertionPt();
    }
    if (auto *PN = dyn_cast<PHINode>(Def)) {
      BasicBlock *BB = PN->getParent();
      BasicBlock::iterator It = BB->getFirstInsertionPt();
      if (It == BB->end()) {
        // A catchswitch block holds PHI nodes and nothing else.
        lateRefFatal(F, "a merged compressed reference is defined in a block "
                        "that cannot hold code");
      }
      return &*It;
    }
    if (auto *I = dyn_cast<Instruction>(Def)) return I->getNextNode();
    return &*F.getEntryBlock().getFirstInsertionPt();
  }

  // 64-bit pointer for compressed value `E`, computed where `E` is defined.
  Value *materializeDecoded(Value *E, CallInst *Proto) {
    Function *Helper = Proto->getCalledFunction();
    auto Key = std::make_pair(Helper, E);
    auto It = Decoded.find(Key);
    if (It != Decoded.end()) return It->second;

    Type *PtrTy = Proto->getType();
    if (isLateEncodeCall(E)) {
      Value *P = cast<CallInst>(E)->getArgOperand(0);
      if (P->getType() == PtrTy) {
        Decoded[Key] = P;
        return P;
      }
    }
    if (auto *C = dyn_cast<Constant>(E)) {
      if (C->isNullValue()) {
        Value *N = Constant::getNullValue(PtrTy);
        Decoded[Key] = N;
        return N;
      }
    }
    if (auto *PN = dyn_cast<PHINode>(E)) {
      IRBuilder<> B(PN);
      PHINode *NewPN = B.CreatePHI(PtrTy, PN->getNumIncomingValues());
      Decoded[Key] = NewPN;
      // Every edge gets its entry before any value is made: a value that an
      // invoke defines splits the invoke's normal edge, which may lead to this
      // very block, and the split updates the entries of all its PHI nodes.
      for (BasicBlock *In : PN->blocks()) {
        NewPN->addIncoming(PoisonValue::get(PtrTy), In);
      }
      for (unsigned i = 0, n = PN->getNumIncomingValues(); i != n; ++i) {
        NewPN->setIncomingValue(
            i, materializeDecoded(PN->getIncomingValue(i), Proto));
      }
      return NewPN;
    }
    if (auto *SI = dyn_cast<SelectInst>(E)) {
      Value *T = materializeDecoded(SI->getTrueValue(), Proto);
      Value *Fv = materializeDecoded(SI->getFalseValue(), Proto);
      IRBuilder<> B(SI->getNextNode());
      Value *NewSI = B.CreateSelect(SI->getCondition(), T, Fv);
      Decoded[Key] = NewSI;
      return NewSI;
    }
    if (auto *I = dyn_cast<Instruction>(E)) {
      if (isCompressedPassThroughCast(I)) {
        SmallPtrSet<Value *, 4> Visited;
        if (compressedMayBeStale(I->getOperand(0), I, false, Visited)) {
          lateRefFatal(F, "a cast of a compressed reference was moved past a "
                          "safepoint");
        }
      }
    }
    IRBuilder<> B(insertPtAfterDef(E));
    auto *NewCall = cast<CallInst>(Proto->clone());
    NewCall->setArgOperand(0, E);
    B.Insert(NewCall);
    Decoded[Key] = NewCall;
    return NewCall;
  }
};

// Whether a use of a compressed value reads the same before and after a
// safepoint: null and static objects, all the constants there are, never move,
// and no other object ever becomes one of them.
static bool isCompareWithConstant(const Instruction *I) {
  const auto *Cmp = dyn_cast<ICmpInst>(I);
  return Cmp && Cmp->isEquality() &&
         (isa<Constant>(Cmp->getOperand(0)) ||
          isa<Constant>(Cmp->getOperand(1)));
}

// Fails if a value derived from an encode through PHI/select/cast nodes reaches
// one of its users across a safepoint. A null test may: LLVM merges encodes and
// forwards them to a load after a call that only reads memory, which this pass
// still takes for a safepoint, or sinks the test below any call.
static void verifyEncodedForward(LateRefContext &Ctx, Instruction *V,
                                 SmallPtrSetImpl<Instruction *> &Visited) {
  if (!Visited.insert(V).second) return;
  for (Use &U : V->uses()) {
    auto *UI = dyn_cast<Instruction>(U.getUser());
    if (!UI || isCompareWithConstant(UI)) continue;
    bool IsPhiUse = isa<PHINode>(UI);
    Instruction *UsePt =
        IsPhiUse ? cast<PHINode>(UI)->getIncomingBlock(U)->getTerminator() : UI;
    if (Ctx.crossesSafepoint(V, UsePt, IsPhiUse)) {
      lateRefFatal(Ctx.F, "a merged compressed reference is live across a "
                          "safepoint");
    }
    if (IsPhiUse || isa<SelectInst>(UI) || isCompressedPassThroughCast(UI)) {
      verifyEncodedForward(Ctx, UI, Visited);
    }
  }
}

// `PN`, in a landing pad block, reads encode `C` over the unwind edge from
// `Pred`, and a safepoint (as a rule the invoke that ends `Pred`) lies between
// the two. An unwind edge cannot be split and cannot hold code, so the encode
// moves below the pad: a pointer PHI carries the reference over that edge, a
// flag PHI records whether the edge was the one taken, and the encode runs
// only then. `PN` keeps a placeholder for the edge, and its users read the
// merge of the fresh encode and `PN`. Returns the new encode.
static CallInst *encodeBelowLandingPad(LateRefContext &Ctx, PHINode *PN,
                                       BasicBlock *Pred, CallInst *C,
                                       SmallVectorImpl<CallInst *> &Encodes,
                                       SmallVectorImpl<PHINode *> &DeadPhis) {
  Function &F = Ctx.F;
  BasicBlock *Pad = PN->getParent();
  if (!Pad->isLandingPad()) {
    // Funclet pads (catchswitch, catchpad, cleanuppad) have their own rules
    // for what may follow them; the backend does not emit them.
    lateRefFatal(F, "a compressed reference is live across a safepoint into "
                    "an exception pad that is not a landing pad");
  }
  Value *P = C->getArgOperand(0);
  if (Pad->getSinglePredecessor()) {
    // The unwind edge is the only way in, so `PN` is `C` itself: encode the
    // reference at the top of the pad, with no flag to test.
    auto *NewCall = cast<CallInst>(C->clone());
    IRBuilder<>(&*Pad->getFirstInsertionPt()).Insert(NewCall);
    PN->replaceAllUsesWith(NewCall);
    // The caller may still hold uses of `PN`: unhook it now, erase it later.
    for (unsigned i = 0, n = PN->getNumIncomingValues(); i != n; ++i) {
      PN->setIncomingValue(i, Constant::getNullValue(PN->getType()));
    }
    DeadPhis.push_back(PN);
    // The users of `PN` now read an encode, which can be repaired across
    // later safepoints like any other.
    Encodes.push_back(NewCall);
    return NewCall;
  }
  Type *PtrTy = P->getType();
  LLVMContext &Cx = F.getContext();
  unsigned N = PN->getNumIncomingValues();
  IRBuilder<> PhiB(PN);
  PHINode *PtrPN = PhiB.CreatePHI(PtrTy, N);
  PHINode *FlagPN = PhiB.CreatePHI(Type::getInt1Ty(Cx), N);
  for (unsigned i = 0; i != N; ++i) {
    BasicBlock *In = PN->getIncomingBlock(i);
    bool FromEncode = In == Pred && PN->getIncomingValue(i) == C;
    PtrPN->addIncoming(FromEncode ? P : Constant::getNullValue(PtrTy), In);
    FlagPN->addIncoming(ConstantInt::getBool(Cx, FromEncode), In);
    if (FromEncode) {
      PN->setIncomingValue(i, Constant::getNullValue(PN->getType()));
    }
  }
  SmallVector<Use *, 8> PhiUses;
  for (Use &U : PN->uses()) PhiUses.push_back(&U);

  Instruction *SplitPt = &*Pad->getFirstInsertionPt();
  Instruction *ThenTerm =
      SplitBlockAndInsertIfThen(FlagPN, SplitPt, /*Unreachable=*/false);
  Ctx.BlockHasSafepoint.clear();
  auto *NewCall = cast<CallInst>(C->clone());
  NewCall->setArgOperand(0, PtrPN);
  IRBuilder<>(ThenTerm).Insert(NewCall);
  BasicBlock *Tail = SplitPt->getParent();
  PHINode *Merged =
      IRBuilder<>(Tail, Tail->begin()).CreatePHI(PN->getType(), 2);
  Merged->addIncoming(NewCall, ThenTerm->getParent());
  Merged->addIncoming(PN, Pad);
  for (Use *U : PhiUses) U->set(Merged);
  return NewCall;
}

static void repairLateCompressedRefs(Function &F, HelixStatepointStats &Stats) {
  SmallVector<CallInst *, 32> Decodes;
  SmallVector<CallInst *, 32> Encodes;
  for (BasicBlock &BB : F) {
    for (Instruction &I : BB) {
      if (auto *II = dyn_cast<InvokeInst>(&I)) {
        if (isLateHelper(II->getCalledFunction())) {
          lateRefFatal(F, "a late compressed-reference helper is invoked");
        }
      }
      if (isLateDecodeCall(&I)) Decodes.push_back(cast<CallInst>(&I));
      else if (isLateEncodeCall(&I)) Encodes.push_back(cast<CallInst>(&I));
    }
  }
  if (Decodes.empty() && Encodes.empty()) return;
  Stats.LateDecodes += Decodes.size();
  Stats.LateEncodes += Encodes.size();

  LateRefContext Ctx(F);

  // Decodes first: a repaired decode(encode(P)) removes a use of the encode.
  for (CallInst *D : Decodes) {
    Value *E = D->getArgOperand(0);
    SmallPtrSet<Value *, 8> Visited;
    if (!Ctx.compressedMayBeStale(E, D, false, Visited)) continue;
    bool RoundTrip = isLateEncodeCall(E);
    Value *V = Ctx.materializeDecoded(E, D);
    D->replaceAllUsesWith(V);
    D->eraseFromParent();
    Stats.LateDecodesRepaired++;
    if (RoundTrip) Stats.LateRoundTripsFolded++;
  }

  // By index: a repair can add an encode whose own uses need the same care.
  for (size_t EI = 0; EI != Encodes.size(); ++EI) {
    CallInst *C = Encodes[EI];
    SmallVector<Use *, 8> Uses;
    for (Use &U : C->uses()) Uses.push_back(&U);
    SmallVector<Instruction *, 4> Clones;
    SmallVector<PHINode *, 2> DeadPhis;
    for (Use *U : Uses) {
      // Already redirected, together with another entry of the same PHI node.
      if (U->get() != C) continue;
      auto *UI = dyn_cast<Instruction>(U->getUser());
      if (!UI) continue;
      auto *PN = dyn_cast<PHINode>(UI);
      if (!PN) {
        if (!Ctx.crossesSafepoint(C, UI)) continue;
        IRBuilder<> B(UI);
        auto *NewCall = cast<CallInst>(C->clone());
        B.Insert(NewCall);
        U->set(NewCall);
        Clones.push_back(NewCall);
        Stats.LateEncodesRepaired++;
        continue;
      }

      BasicBlock *Pred = PN->getIncomingBlock(*U);
      Instruction *Term = Pred->getTerminator();
      if (!Ctx.crossesSafepoint(C, Term, /*ThroughTerminator=*/true)) continue;
      CallInst *NewCall;
      if (PN->getParent()->isEHPad()) {
        // An unwind edge cannot be split and cannot hold code.
        NewCall = encodeBelowLandingPad(Ctx, PN, Pred, C, Encodes, DeadPhis);
      } else {
        Instruction *InsertPt = Term;
        if (isa<InvokeInst>(Term)) {
          // The invoke may be the safepoint: compute the value on its normal
          // edge, after it.
          BasicBlock *Succ = PN->getParent();
          if (Succ->getSinglePredecessor()) {
            // The edge is the only way in, so `PN` is `C` itself, and the top
            // of the block is the edge. (SplitEdge would move `PN` into the
            // block it returns, ahead of anything inserted there.)
            IRBuilder<> B(&*Succ->getFirstInsertionPt());
            NewCall = cast<CallInst>(C->clone());
            B.Insert(NewCall);
            PN->replaceAllUsesWith(NewCall);
            // `Uses` may still point into `PN`: unhook it now, erase it later.
            for (unsigned i = 0, n = PN->getNumIncomingValues(); i != n; ++i) {
              PN->setIncomingValue(i, Constant::getNullValue(PN->getType()));
            }
            DeadPhis.push_back(PN);
            // The users of `PN` now read an encode, which can be repaired
            // across later safepoints like any other.
            Encodes.push_back(NewCall);
            Stats.LateEncodesRepaired++;
            continue;
          }
          BasicBlock *Mid = SplitEdge(Pred, Succ);
          if (!Mid || PN->getParent() != Succ ||
              PN->getBasicBlockIndex(Mid) < 0) {
            lateRefFatal(F, "the normal edge of an invoke that carries a "
                            "compressed reference cannot be split");
          }
          Ctx.BlockHasSafepoint.clear();
          InsertPt = Mid->getTerminator();
          Pred = Mid;
        } else if (isa<CallBrInst>(Term)) {
          lateRefFatal(F, "a compressed reference is live across a safepoint "
                          "into a PHI node over a callbr edge");
        }
        IRBuilder<> B(InsertPt);
        NewCall = cast<CallInst>(C->clone());
        B.Insert(NewCall);
        // A switch or a conditional branch can reach the block over several
        // edges. The PHI node then has one entry per edge, and all of them
        // must read the same value.
        for (unsigned i = 0, n = PN->getNumIncomingValues(); i != n; ++i) {
          if (PN->getIncomingBlock(i) == Pred && PN->getIncomingValue(i) == C) {
            PN->setIncomingValue(i, NewCall);
          }
        }
      }
      Clones.push_back(NewCall);
      Stats.LateEncodesRepaired++;
    }
    for (PHINode *PN : DeadPhis) PN->eraseFromParent();
    SmallPtrSet<Instruction *, 8> Visited;
    auto VerifyUsers = [&](Instruction *Enc) {
      for (User *Usr : Enc->users()) {
        auto *UI = dyn_cast<Instruction>(Usr);
        if (UI && (isa<PHINode>(UI) || isa<SelectInst>(UI) ||
                   isCompressedPassThroughCast(UI))) {
          verifyEncodedForward(Ctx, UI, Visited);
        }
      }
    };
    for (Instruction *NC : Clones) VerifyUsers(NC);
    if (C->use_empty()) C->eraseFromParent();
    else VerifyUsers(C);
  }
}

// True when an addrspace(0) pointer definitely points outside the movable
// Helix GC heap (constants, globals, stack allocas, or C heap / TLS helpers).
static bool isKnownOffHeapRawPtr(const Value *V, unsigned Depth = 0) {
  if (!V || !V->getType()->isPointerTy() ||
      V->getType()->getPointerAddressSpace() != 0) {
    return true;
  }
  if (Depth > 16)
    return false;
  if (const auto *ASC = dyn_cast<AddrSpaceCastInst>(V)) {
    // A raw view of a managed object is the very pointer that needs a pin, so
    // the cast must not be looked through as if both sides were raw.
    return !isGCPtrType(ASC->getPointerOperand()->getType()) ||
           isa<Constant>(ASC->getPointerOperand());
  }
  if (isa<Constant>(V) || isa<GlobalValue>(V) || isa<AllocaInst>(V) ||
      isa<BasicBlock>(V) || isa<InlineAsm>(V)) {
    return true;
  }
  if (const auto *I2P = dyn_cast<IntToPtrInst>(V)) {
    return isa<Constant>(I2P->getOperand(0));
  }
  if (const auto *GEP = dyn_cast<GetElementPtrInst>(V)) {
    return isKnownOffHeapRawPtr(GEP->getPointerOperand(), Depth + 1);
  }
  if (const auto *CB = dyn_cast<CallBase>(V)) {
    if (const Function *Callee = CB->getCalledFunction()) {
      StringRef Name = Callee->getName();
      if (Name == "malloc" || Name == "calloc" || Name == "realloc" ||
          Name == "aligned_alloc" || Name == "strdup" ||
          Name == "scalanative_errno" ||
          Name == "scalanative_currentThreadInfo") {
        return true;
      }
    }
  }
  return false;
}

// An undefined reference is whatever its register happens to hold, and a
// collection would take that for an object. A merge can keep one alive over a
// call although no path that comes from there reads it, so make them all null.
// The merged value need not be a reference yet: a compressed or raw one that is
// decoded after the merge is no better.
static unsigned clearUndefinedRefs(Function &F) {
  unsigned N = 0;
  for (BasicBlock &BB : F) {
    for (Instruction &I : BB) {
      const bool Merges = isa<PHINode, SelectInst, FreezeInst>(I);
      for (Use &U : I.operands()) {
        Type *Ty = U->getType();
        // Poison is undefined, too.
        if (isa<UndefValue>(U.get()) && (Merges || isGCPtrType(Ty))) {
          U.set(Constant::getNullValue(Ty));
          N++;
        }
      }
    }
  }
  return N;
}

// Promote non-escaping pointer `AllocaInst` slots to SSA registers before late
// compressed-reference lowering and statepoint rewriting. In unoptimized
// (`-O0` / `debug`) builds LLVM does not run SROA / `mem2reg`, leaving local
// mutable `var` references in `alloca ptr addrspace(1)` stack slots that would
// otherwise be invisible to `isGCPtrType` SSA root collection. The slots that
// stay in memory are found by `helix::RawStackSlots`.
static unsigned promoteGCAllocas(Function &F, HelixStatepointStats &Stats) {
  if (F.isDeclaration() || !F.hasGC() || F.getGC() != "statepoint-example") {
    return 0;
  }
  // Only drop blocks without a path from the entry: PromoteMemToReg needs that.
  // removeUnreachableBlocks() also turns a call through a null callee into
  // `unreachable`, and unoptimized code relies on that call trapping.
  EliminateUnreachableBlocks(F);

  const DataLayout &DL = F.getParent()->getDataLayout();
  SmallVector<AllocaInst *, 16> CandidateAllocas;
  for (BasicBlock &BB : F) {
    for (Instruction &I : BB) {
      if (auto *AI = dyn_cast<AllocaInst>(&I))
        CandidateAllocas.push_back(AI);
    }
  }
  if (CandidateAllocas.empty())
    return 0;

  for (AllocaInst *AI : CandidateAllocas) {
    if (AI->isArrayAllocation())
      continue;
    auto *PT = dyn_cast<PointerType>(AI->getAllocatedType());
    if (!PT)
      continue;
    uint64_t PtrBytes = DL.getTypeStoreSize(PT);
    SmallVector<MemSetInst *, 2> MemSets;
    for (User *U : AI->users()) {
      if (auto *MSI = dyn_cast<MemSetInst>(U)) {
        if (!MSI->isVolatile() && MSI->getRawDest() == AI) {
          auto *ValCI = dyn_cast<ConstantInt>(MSI->getValue());
          auto *LenCI = dyn_cast<ConstantInt>(MSI->getLength());
          if (ValCI && ValCI->isZero() && LenCI &&
              LenCI->getZExtValue() == PtrBytes) {
            MemSets.push_back(MSI);
          }
        }
      }
    }
    for (MemSetInst *MSI : MemSets) {
      new StoreInst(ConstantPointerNull::get(PT), AI,
                    /*isVolatile=*/false, AI->getAlign(), MSI);
      MSI->eraseFromParent();
    }
  }

  BasicBlock &Entry = F.getEntryBlock();
  Instruction *HoistPt = nullptr;
  for (Instruction &I : Entry) {
    if (!isa<AllocaInst>(&I)) {
      HoistPt = &I;
      break;
    }
  }

  SmallVector<AllocaInst *, 16> ToPromote;
  for (AllocaInst *AI : CandidateAllocas) {
    Type *AllocTy = AI->getAllocatedType();
    if (AllocTy->isPointerTy() && !AI->isArrayAllocation() &&
        isAllocaPromotable(AI)) {
      if (HoistPt && (AI->getParent() != &Entry || HoistPt->comesBefore(AI))) {
        AI->moveBefore(HoistPt);
      }
      ToPromote.push_back(AI);
      continue;
    }
  }

  unsigned Promoted = 0;
  if (!ToPromote.empty()) {
    DominatorTree DT(F);
    PromoteMemToReg(ToPromote, DT);
    Promoted = ToPromote.size();
    Stats.AllocasPromoted += Promoted;

    // A path that never set the slot reads it as undefined.
    Stats.UndefinedRefsCleared += clearUndefinedRefs(F);
  }

  return Promoted;
}

// Repairs and inlines every late compressed-reference helper call in `M`.
static void lowerLateCompressedRefs(Module &M,
                                    const helix::NativeEntries &Entries,
                                    HelixStatepointStats &Stats,
                                    SmallVectorImpl<Function *> &Inlined) {
  SmallVector<Function *, 8> Helpers;
  for (Function &F : M) {
    if (isLateHelper(&F)) Helpers.push_back(&F);
  }
  if (Helpers.empty()) return;
  // Inlining simplifies. An encode behind a call must not find the compressed
  // reference that a decode in front of it was given, as that one is not
  // updated when the object moves.
  std::stable_partition(Helpers.begin(), Helpers.end(), [](const Function *H) {
    return H->hasFnAttribute(kLateEncodeAttr);
  });

  SmallPtrSet<Function *, 32> Callers;
  for (Function *H : Helpers) {
    for (User *U : H->users()) {
      if (auto *CB = dyn_cast<CallBase>(U)) {
        if (CB->getCalledFunction() == H) Callers.insert(CB->getFunction());
      }
    }
  }
  for (Function &F : M) {
    if (!Callers.count(&F) || isLateHelper(&F)) continue;
    if ((F.hasGC() && F.getGC() == "statepoint-example") ||
        Entries.contains(F)) {
      repairLateCompressedRefs(F, Stats);
    }
  }

  if (std::getenv("HELIX_SP_VERIFY")) {
    for (Function &F : M) {
      if (F.hasGC() && !isLateHelper(&F)) helix::markFixedDecodes(F);
    }
  }

  SmallPtrSet<Function *, 32> InlinedSet;
  for (Function *H : Helpers) {
    if (H->isDeclaration()) {
      // Stays a call into the module that defines the helper, see
      // `HelixLinkedHelpersPass`. It never reaches a safepoint.
      for (User *U : H->users()) {
        auto *CB = dyn_cast<CallBase>(U);
        if (CB && CB->getCalledFunction() == H) Stats.LateHelperCallsLeft++;
      }
      continue;
    }
    SmallVector<CallBase *, 32> Calls;
    for (User *U : H->users()) {
      if (auto *CB = dyn_cast<CallBase>(U)) {
        if (CB->getCalledFunction() == H && CB->getFunction() != H) {
          Calls.push_back(CB);
        }
      }
    }
    const bool OnlyStatic =
        H->getName().starts_with("scalanative_GC_helix_late_decode_static");
    for (CallBase *CB : Calls) {
      Function *Caller = CB->getFunction();
      if (OnlyStatic) helix::markFixed(CB->getArgOperand(0));
      InlineFunctionInfo IFI;
      if (!InlineFunction(*CB, IFI).isSuccess()) continue;
      Stats.LateHelpersInlined++;
      // For the same reason nothing simplifies a function without statepoints.
      if (Entries.contains(*Caller)) continue;
      if (InlinedSet.insert(Caller).second) Inlined.push_back(Caller);
    }
    H->removeDeadConstantUsers();
    if (H->use_empty() && H->isDiscardableIfUnused()) H->eraseFromParent();
  }
}

static void runOnFunction(Function &F, Module &M,
                          HelixStatepointStats &Stats,
                          unsigned &VarArgThunkCounter) {
  if (F.isDeclaration() || !F.hasGC() || F.getGC() != "statepoint-example") {
    Stats.FunctionsSkippedNoGC++;
    return;
  }

  // Split shared landingpads before building DominatorTree / collecting SPs.
  Stats.SharedLPsSplit += splitSharedLandingPads(F);

  // Double-check no shared landingpads remain.
  for (BasicBlock &BB : F) {
    if (BB.isLandingPad() && !BB.getSinglePredecessor() && !pred_empty(&BB)) {
      Stats.FunctionsSkippedSharedLP++;
      F.clearGC();
      return;
    }
  }

  stripNonValidDataFromBody(F);
  promoteRawAddrSpacePhis(F);
  SmallVector<std::pair<CallBase *, WeakTrackingVH>, 4> AddressPins;
  {
    helix::AddressBits Bits(
        F, [](const CallBase &CB) { return isSafepointCall(CB); },
        [](const Value *V) { return !isNonGCValue(V); });
    Bits.run();
    AddressPins = std::move(Bits.Pins);
    Stats.AddressBitsRecomputed += Bits.Recomputed;
    Stats.AddressBitsSplit += Bits.Split;
    Stats.AddressBitsMerged += Bits.Merged;
  }
  rematDerivedRawPtrs(F);
  Stats.UndefinedRefsCleared += clearUndefinedRefs(F);

  // Normalize invoke normal destinations BEFORE DominatorTree & liveness
  // (upstream RewriteStatepointsForGC.cpp normalizeForInvokeSafepoint L1399-L1410):
  // split multi-predecessor normal edges and fold single-entry PHINodes so
  // gc.result / gc.relocate execute before any use in NormalDest.
  {
    SmallVector<InvokeInst *, 16> InvokesToNorm;
    for (BasicBlock &BB : F) {
      if (auto *II = dyn_cast<InvokeInst>(BB.getTerminator())) {
        if (isSafepointCall(*II)) {
          InvokesToNorm.push_back(II);
        }
      }
    }
    for (InvokeInst *II : InvokesToNorm) {
      BasicBlock *OrigBB = II->getParent();
      BasicBlock *NormDest = II->getNormalDest();
      if (!NormDest->getSinglePredecessor()) {
        NormDest = SplitEdge(OrigBB, NormDest);
      }
      FoldSingleEntryPHINodes(NormDest);
      // Likewise on the unwind edge: a PHI node of the landing pad reads its
      // value at the invoke, ahead of the gc.relocate calls that follow the
      // pad, so it would keep the stale pointer. Shared pads were split above.
      BasicBlock *UnwindDest = II->getUnwindDest();
      if (UnwindDest->getSinglePredecessor()) {
        FoldSingleEntryPHINodes(UnwindDest);
      }
    }
  }

  DominatorTree DT(F);

  SmallVector<CallBase *, 16> Safepoints;
  for (BasicBlock &BB : F) {
    if (!DT.isReachableFromEntry(&BB)) continue;
    for (Instruction &I : BB) {
      if (auto *CB = dyn_cast<CallBase>(&I)) {
        if (isSafepointCall(*CB)) {
          Safepoints.push_back(CB);
        } else if (!CB->isInlineAsm() && !isa<IntrinsicInst>(CB) &&
                   !isa<GCStatepointInst>(CB)) {
          Stats.LeafCallsSkipped++;
        }
      }
    }
  }

  if (Safepoints.empty()) {
    Stats.FunctionsNoSafepoints++;
    return;
  }

  Stats.FunctionsProcessed++;

  // The words of raw stack slots that each safepoint has to report, found
  // while the calls are still the original ones.
  DenseMap<CallBase *, SmallVector<helix::RawStackSlots::Words, 4>> SlotWords;
  if (helix::RawStackSlots Slots(F); !Slots.empty()) {
    for (CallBase *CB : Safepoints) {
      auto Words = Slots.wordsAt(*CB);
      if (Words.empty()) continue;
      for (const auto &W : Words)
        Stats.StackSlotWords += W.Count;
      SlotWords[CB] = std::move(Words);
    }
  }

  // 1. Gather all candidate GC pointer values in reachable blocks.
  SmallVector<Value *, 32> Candidates;
  DenseMap<Value *, unsigned> CandIndex;
  auto addCand = [&](Value *V) {
    if (isNonGCValue(V)) return;
    if (auto *I = dyn_cast<Instruction>(V)) {
      if (!DT.isReachableFromEntry(I->getParent())) return;
    }
    if (CandIndex.count(V)) return;
    unsigned Idx = Candidates.size();
    Candidates.push_back(V);
    CandIndex[V] = Idx;
  };

  for (Argument &Arg : F.args()) addCand(&Arg);
  for (BasicBlock &BB : F) {
    if (!DT.isReachableFromEntry(&BB)) continue;
    for (Instruction &I : BB) {
      addCand(&I);
    }
  }

  // Add the base nodes. They are candidates too, further down: also one that
  // only another base node reads is live across the safepoints in between, and
  // without a relocation there it would hand on the address from before a
  // collection.
  DenseMap<Value *, Value *> BaseCache;
  DenseSet<Value *> KnownNonPure;
  BaseNodeList BaseNodes;
  for (size_t i = 0, e = Candidates.size(); i < e; ++i) {
    resolveBasePointer(Candidates[i], BaseCache, KnownNonPure, BaseNodes);
  }
  foldEqualBaseNodes(BaseNodes, BaseCache);
  for (auto &Entry : BaseNodes) addCand(Entry.first);

  // Pin the objects whose raw addresses are passed to a safepoint call.
  //
  // A raw pointer into a managed object (the address of a field or of an
  // array element) that is handed to a call has to stay valid inside the
  // callee, which may collect, block in a system call or pass the pointer on.
  // The callee sees a plain pointer of unknown origin, so no stack map of its
  // own can keep the object in place, and in this frame the object may even
  // be dead after the call. Record an address inside the object, one byte past
  // its start, as a root of its own at this statepoint: the collector cannot
  // relocate a root that does not point at the start of an object, so it
  // keeps the object alive and where it is for as long as the call is on the
  // stack. Nothing reads the relocated value.
  auto createRawSelfPin = [&](Value *RawV,
                              Instruction *Before) -> Instruction * {
    IRBuilder<> PB(Before);
    Type *WordTy =
        F.getParent()->getDataLayout().getIntPtrType(F.getContext());
    Value *AsInt = RawV->getType()->isPointerTy()
                       ? PB.CreatePtrToInt(RawV, WordTy)
                       : PB.CreateZExtOrTrunc(RawV, WordTy);
    Value *Tagged = PB.CreateOr(AsInt, ConstantInt::get(WordTy, 1));
    return cast<Instruction>(PB.CreateIntToPtr(
        Tagged, PointerType::get(F.getContext(), 1), "helix.rawpin"));
  };
  DenseMap<CallBase *, SmallVector<Instruction *, 2>> RawArgPins;
  DenseMap<CallBase *, SmallPtrSet<Value *, 4>> PinnedRawVals;
  {
    DenseMap<Instruction *, Value *> PinOrigRawArg;
    Constant *NoObject =
        ConstantPointerNull::get(PointerType::get(F.getContext(), 1));
    // The managed object that a raw (addrspace 0) pointer points into, or
    // null where it has no managed origin in this function (an argument, a
    // load, a call). Follows the pointer back through GEPs and casts to the
    // addrspacecast that left the managed address space, and mirrors selects
    // and PHI nodes of raw pointers with ones of their objects.
    DenseMap<Value *, Value *> ObjectOf;
    SmallVector<Instruction *, 8> Mirrors;
    unsigned Budget = 0;
    std::function<Value *(Value *)> objectOf = [&](Value *V) -> Value * {
      if (auto It = ObjectOf.find(V); It != ObjectOf.end())
        return It->second;
      if (Budget == 0)
        return nullptr;
      --Budget;
      Value *Obj = NoObject;
      if (auto *ASC = dyn_cast<AddrSpaceCastInst>(V)) {
        Value *Src = ASC->getPointerOperand();
        if (isGCPtrType(ASC->getSrcTy()) && !isNonGCValue(Src)) {
          Value *Base =
              resolveBasePointer(Src, BaseCache, KnownNonPure, BaseNodes);
          auto *BaseI = Base ? dyn_cast<Instruction>(Base) : nullptr;
          bool Usable =
              Base && !isa<Constant>(Base) &&
              (!BaseI || (DT.isReachableFromEntry(BaseI->getParent()) &&
                          DT.dominates(BaseI, ASC)));
          Obj = Usable ? Base : Src;
        }
      } else if (auto *GEP = dyn_cast<GetElementPtrInst>(V)) {
        Obj = objectOf(GEP->getPointerOperand());
      } else if (isa<BitCastInst>(V) || isa<FreezeInst>(V)) {
        Obj = objectOf(cast<Instruction>(V)->getOperand(0));
      } else if (auto *SI = dyn_cast<SelectInst>(V)) {
        Value *T = objectOf(SI->getTrueValue());
        Value *E = T ? objectOf(SI->getFalseValue()) : nullptr;
        if (!T || !E) {
          Obj = nullptr;
        } else if (T == E) {
          Obj = T;
        } else {
          auto *Mirror =
              SelectInst::Create(SI->getCondition(), T, E, "helix.pin.obj");
          Mirror->insertInto(SI->getParent(), SI->getIterator());
          Mirrors.push_back(Mirror);
          Obj = Mirror;
        }
      } else if (auto *PN = dyn_cast<PHINode>(V)) {
        auto *Mirror = PHINode::Create(
            NoObject->getType(), PN->getNumIncomingValues(), "helix.pin.obj");
        Mirror->insertInto(PN->getParent(), PN->getIterator());
        Mirrors.push_back(Mirror);
        ObjectOf[V] = Mirror; // The PHI node may reach itself around a loop.
        Obj = Mirror;
        for (unsigned i = 0, n = PN->getNumIncomingValues(); i != n; ++i) {
          Value *Inc = objectOf(PN->getIncomingValue(i));
          if (!Inc)
            Obj = nullptr;
          Mirror->addIncoming(Inc ? Inc : NoObject, PN->getIncomingBlock(i));
        }
      }
      if (!Obj) {
        ObjectOf.erase(V); // Out of budget: not an answer to remember.
      } else {
        ObjectOf[V] = Obj;
      }
      return Obj;
    };

    // Whether the pointer may be one whose origin is not known. The mirrors
    // above are null for it.
    auto mayBeUnknown = [&](Value *Raw) {
      SmallPtrSet<Value *, 8> Seen;
      SmallVector<Value *, 8> Work(1, Raw);
      while (!Work.empty()) {
        Value *V = Work.pop_back_val();
        if (isa<Constant>(V) || !Seen.insert(V).second) continue;
        if (auto *PN = dyn_cast<PHINode>(V)) {
          append_range(Work, PN->incoming_values());
        } else if (auto *SI = dyn_cast<SelectInst>(V)) {
          Work.push_back(SI->getTrueValue());
          Work.push_back(SI->getFalseValue());
        } else if (isa<GetElementPtrInst>(V) || isa<BitCastInst>(V) ||
                   isa<FreezeInst>(V)) {
          Work.push_back(cast<Instruction>(V)->getOperand(0));
        } else if (auto *ASC = dyn_cast<AddrSpaceCastInst>(V)) {
          if (!isGCPtrType(ASC->getSrcTy())) return true;
        } else if (!isKnownOffHeapRawPtr(V)) {
          return true;
        }
      }
      return false;
    };

    for (CallBase *CB : Safepoints) {
      SmallPtrSet<Value *, 4> Pinned;
      auto &PinnedRaws = PinnedRawVals[CB];
      for (Value *A : CB->args()) {
        if ((!isa<Instruction>(A) && !isa<Argument>(A)) ||
            !A->getType()->isPointerTy() ||
            A->getType()->getPointerAddressSpace() != 0 ||
            isKnownOffHeapRawPtr(A)) {
          continue;
        }
        Budget = 64;
        Value *Obj = objectOf(A);
        if (!Obj) {
          // Too large a web of PHI nodes to follow. Forget what was
          // learned on the way, part of which is incomplete, and fall
          // back to a direct
          // `(raw | 1)` self-pin below.
          Stats.RawArgPinsSkipped++;
          ObjectOf.clear();
          Obj = NoObject;
        }
        if (!isa<Constant>(Obj)) {
          auto *ObjI = dyn_cast<Instruction>(Obj);
          bool ObjDom = !ObjI || (DT.isReachableFromEntry(ObjI->getParent()) &&
                                  DT.dominates(ObjI, CB));
          if (ObjDom) {
            PinnedRaws.insert(A);
            if (Pinned.insert(Obj).second) {
              IRBuilder<> PB(CB);
              auto *Pin = cast<Instruction>(PB.CreateConstGEP1_64(
                  Type::getInt8Ty(F.getContext()), Obj, 1, "helix.pin"));
              RawArgPins[CB].push_back(Pin);
              PinOrigRawArg[Pin] = A;
              Stats.RawArgPins++;
            }
            if (is_contained(Mirrors, ObjI) && mayBeUnknown(A)) {
              RawArgPins[CB].push_back(createRawSelfPin(A, CB));
              Stats.RawArgPins++;
            }
            continue;
          }
        }
        if (PinnedRaws.insert(A).second) {
          RawArgPins[CB].push_back(createRawSelfPin(A, CB));
          Stats.RawArgPins++;
        }
      }
    }

    // Keep the mirrors that a pin reads, directly or through other mirrors,
    // and drop the rest. Then fold those that mirror nothing but pointers
    // without a managed origin, replacing any collapsed GEP pin with a direct
    // `(raw | 1)` self-pin so opaque raw-pointer PHIs stay pinned.
    SmallPtrSet<Instruction *, 8> MirrorSet(Mirrors.begin(), Mirrors.end());
    SmallPtrSet<Instruction *, 8> Needed;
    SmallVector<Instruction *, 8> Worklist;
    auto need = [&](Value *V) {
      auto *I = dyn_cast<Instruction>(V);
      if (I && MirrorSet.count(I) && Needed.insert(I).second) {
        Worklist.push_back(I);
      }
    };
    for (auto &Entry : RawArgPins) {
      for (Instruction *Pin : Entry.second) {
        if (isa<GetElementPtrInst>(Pin))
          need(Pin->getOperand(0));
      }
    }
    while (!Worklist.empty()) {
      for (Value *Op : Worklist.pop_back_val()->operands()) need(Op);
    }
    for (Instruction *M : Mirrors) {
      if (!Needed.count(M)) M->replaceAllUsesWith(NoObject);
    }
    for (Instruction *M : Mirrors) {
      if (!Needed.count(M)) M->eraseFromParent();
    }
    for (bool Changed = true; Changed;) {
      Changed = false;
      for (Instruction *M : Mirrors) {
        if (!Needed.count(M)) continue;
        bool Empty = false;
        if (auto *PN = dyn_cast<PHINode>(M)) {
          Empty = all_of(PN->incoming_values(), [&](Value *Inc) {
            return Inc == NoObject || Inc == PN;
          });
        } else {
          Empty = M->getOperand(1) == NoObject && M->getOperand(2) == NoObject;
        }
        if (!Empty) continue;
        M->replaceAllUsesWith(NoObject);
        M->eraseFromParent();
        Needed.erase(M);
        Changed = true;
      }
    }
    for (auto &Entry : RawArgPins) {
      CallBase *CB = Entry.first;
      SmallVector<Instruction *, 2> FallbackPins;
      erase_if(Entry.second, [&](Instruction *Pin) {
        if (!isa<GetElementPtrInst>(Pin) || Pin->getOperand(0) != NoObject) {
          return false;
        }
        if (Value *OrigA = PinOrigRawArg.lookup(Pin)) {
          FallbackPins.push_back(createRawSelfPin(OrigA, CB));
        } else {
          Stats.RawArgPins--;
        }
        Pin->eraseFromParent();
        return true;
      });
      for (Instruction *FP : FallbackPins)
        Entry.second.push_back(FP);
    }
    // What is left are objects: bases of their own, and values that other
    // safepoints on the way to the call have to relocate like any other.
    for (Instruction *M : Mirrors) {
      if (!Needed.count(M)) continue;
      BaseCache[M] = M;
      addCand(M);
    }
    for (auto &Entry : RawArgPins) {
      for (Instruction *Pin : Entry.second) {
        if (isa<GetElementPtrInst>(Pin))
          addCand(Pin->getOperand(0));
      }
    }
  }

  // Numbers computed from an address that stay as they are.
  for (auto &[CB, Place] : AddressPins) {
    if (Place) RawArgPins[CB].push_back(createRawSelfPin(Place, CB));
  }

  // The pins above may have brought new values.
  for (size_t i = 0, e = Candidates.size(); i < e; ++i) {
    resolveBasePointer(Candidates[i], BaseCache, KnownNonPure, BaseNodes);
  }
  for (auto &Entry : BaseNodes) addCand(Entry.first);
  const unsigned NumCands = Candidates.size();

  // 2. Collect the candidates that are live across each safepoint
  //    (distinguishing normal/unwind for InvokeInst).
  //
  // Liveness is computed one value at a time, from its uses back to its
  // definition, which SSA form makes exact: a value is live into a block iff
  // the block lies on a path from the definition to a use that does not pass
  // the definition again. The work and the memory are then proportional to
  // the live sets that are produced. A block-by-value bit matrix is not: the
  // functions that a release build inlines into tens of thousands of blocks
  // and values would need gigabytes for it.
  struct SPInfo {
    CallBase *CB;
    SmallVector<Value *, 8> NormalLive;
    SmallVector<Value *, 8> UnwindLive;
    SmallVector<Value *, 8> AllLive; // Deduplicated union + bases + pins
    SmallVector<Instruction *, 2> Pins;
    DenseMap<Value *, unsigned> LiveIdx;
  };
  SmallVector<SPInfo, 16> SPInfos;
  DenseSet<CallBase *> SPSet(Safepoints.begin(), Safepoints.end());

  auto dominatesSP = [&](Value *V, Instruction *SP) -> bool {
    if (auto *I = dyn_cast<Instruction>(V)) {
      if (!DT.isReachableFromEntry(I->getParent())) return false;
      return DT.dominates(I, SP);
    }
    return true;
  };

  // Reachable blocks by number, and the safepoints of each one as a range of
  // SPInfos, last safepoint of the block first.
  DenseMap<const BasicBlock *, unsigned> BlockNo;
  SmallVector<BasicBlock *, 32> Blocks;
  SmallVector<std::pair<unsigned, unsigned>, 32> BlockSPs;
  for (BasicBlock &BB : F) {
    if (!DT.isReachableFromEntry(&BB)) continue;
    BlockNo[&BB] = Blocks.size();
    Blocks.push_back(&BB);
    unsigned First = SPInfos.size();
    for (Instruction &I : reverse(BB)) {
      if (auto *CB = dyn_cast<CallBase>(&I)) {
        if (SPSet.count(CB)) {
          SPInfos.emplace_back();
          SPInfos.back().CB = CB;
        }
      }
    }
    BlockSPs.push_back({First, static_cast<unsigned>(SPInfos.size())});
  }

  {
    // Per block facts about the value at hand. A fact holds when its entry
    // names that value, so nothing has to be cleared between values.
    const unsigned NumBlocks = Blocks.size();
    const unsigned None = ~0u;
    SmallVector<unsigned, 0> LiveInOf(NumBlocks, None);
    SmallVector<unsigned, 0> LiveOutOf(NumBlocks, None);
    SmallVector<unsigned, 0> NormalEdgeOf(NumBlocks, None);
    SmallVector<unsigned, 0> UnwindEdgeOf(NumBlocks, None);
    SmallVector<unsigned, 0> LastUseOf(NumBlocks, None);
    SmallVector<unsigned, 0> TouchedBy(NumBlocks, None);
    SmallVector<Instruction *, 0> LastUse(NumBlocks, nullptr);
    SmallVector<unsigned, 32> Touched, Work;

    for (unsigned Idx = 0; Idx < NumCands; ++Idx) {
      Value *V = Candidates[Idx];
      auto *Def = dyn_cast<Instruction>(V);
      // A value that is not an instruction is defined before the entry block.
      unsigned DefNo = None;
      if (Def) {
        auto DefIt = BlockNo.find(Def->getParent());
        if (DefIt == BlockNo.end()) continue;
        DefNo = DefIt->second;
      }

      auto touch = [&](unsigned No) {
        if (TouchedBy[No] == Idx) return;
        TouchedBy[No] = Idx;
        Touched.push_back(No);
      };
      auto liveIn = [&](unsigned No) {
        if (No == DefNo || LiveInOf[No] == Idx) return;
        LiveInOf[No] = Idx;
        touch(No);
        Work.push_back(No);
      };
      // The value is live on the edge from `Pred` to `Succ`.
      auto liveOnEdge = [&](BasicBlock *Pred, BasicBlock *Succ) {
        auto PredIt = BlockNo.find(Pred);
        if (PredIt == BlockNo.end()) return;
        unsigned No = PredIt->second;
        LiveOutOf[No] = Idx;
        if (auto *II = dyn_cast<InvokeInst>(Pred->getTerminator())) {
          if (II->getNormalDest() == Succ) NormalEdgeOf[No] = Idx;
          if (II->getUnwindDest() == Succ) UnwindEdgeOf[No] = Idx;
        }
        touch(No);
        liveIn(No);
      };

      for (Use &U : V->uses()) {
        auto *UI = dyn_cast<Instruction>(U.getUser());
        if (!UI) continue;
        auto UseIt = BlockNo.find(UI->getParent());
        if (UseIt == BlockNo.end() || UI->getFunction() != &F) continue;
        if (auto *PN = dyn_cast<PHINode>(UI)) {
          // A PHI reads its operand at the end of the incoming block.
          liveOnEdge(PN->getIncomingBlock(U), PN->getParent());
          continue;
        }
        unsigned No = UseIt->second;
        if (LastUseOf[No] != Idx || LastUse[No]->comesBefore(UI)) {
          LastUseOf[No] = Idx;
          LastUse[No] = UI;
        }
        touch(No);
        liveIn(No);
      }
      while (!Work.empty()) {
        BasicBlock *BB = Blocks[Work.pop_back_val()];
        for (BasicBlock *Pred : predecessors(BB)) liveOnEdge(Pred, BB);
      }

      for (unsigned No : Touched) {
        auto [First, Last] = BlockSPs[No];
        if (First == Last) continue;
        const bool LiveIn = LiveInOf[No] == Idx;
        const bool LiveOut = LiveOutOf[No] == Idx;
        Instruction *Tail = LastUseOf[No] == Idx ? LastUse[No] : nullptr;
        for (unsigned SP = First; SP != Last; ++SP) {
          SPInfo &Info = SPInfos[SP];
          CallBase *CB = Info.CB;
          if (CB == V) continue;
          // Defined before the safepoint?
          if (!LiveIn && !(No == DefNo && Def &&
                           (isa<PHINode>(Def) || Def->comesBefore(CB)))) {
            continue;
          }
          bool Normal, Unwind = false;
          if (isa<InvokeInst>(CB)) {
            Normal = NormalEdgeOf[No] == Idx;
            Unwind = UnwindEdgeOf[No] == Idx;
          } else {
            Normal = LiveOut || (Tail && CB->comesBefore(Tail));
          }
          if (!Normal && !Unwind) continue;
          if (!dominatesSP(V, CB)) {
            Stats.NonDomLiveFiltered++;
            if (debugNonDomEnabled() && Stats.NonDomLiveFiltered <= 20) {
              errs() << "[HelixSP NonDom] fn=" << F.getName()
                     << " val=" << *V << " sp=" << *CB << "\n";
            }
            continue;
          }
          if (Normal) Info.NormalLive.push_back(V);
          if (Unwind) Info.UnwindLive.push_back(V);
          if (isa<InvokeInst>(CB)) Info.AllLive.push_back(V);
        }
      }
      Touched.clear();
    }

    // Pin non-off-heap `addrspace(0)` raw pointers (e.g. `Boxes.boxToPtr`'s
    // `rawptr` parameter, `Array.atRaw` / `ObjectArray.atRawUnsafe` results, or
    // `BasicMonitor` `$this` pointers) that remain live across safepoints after
    // `rematDerivedRawPtrs` has rematerialized inline `addrspacecast` chains.
    SmallVector<Value *, 16> RawCandidates;
    auto addRawCand = [&](Value *V) {
      if (!V || !V->getType()->isPointerTy() ||
          V->getType()->getPointerAddressSpace() != 0 ||
          isKnownOffHeapRawPtr(V)) {
        return;
      }
      RawCandidates.push_back(V);
    };
    for (Argument &Arg : F.args())
      addRawCand(&Arg);
    for (BasicBlock *BB : Blocks) {
      for (Instruction &I : *BB)
        addRawCand(&I);
    }

    if (!RawCandidates.empty()) {
      std::fill(LiveInOf.begin(), LiveInOf.end(), None);
      std::fill(LiveOutOf.begin(), LiveOutOf.end(), None);
      std::fill(NormalEdgeOf.begin(), NormalEdgeOf.end(), None);
      std::fill(UnwindEdgeOf.begin(), UnwindEdgeOf.end(), None);
      std::fill(LastUseOf.begin(), LastUseOf.end(), None);
      std::fill(TouchedBy.begin(), TouchedBy.end(), None);
      std::fill(LastUse.begin(), LastUse.end(), nullptr);

      for (unsigned RIdx = 0, REnd = RawCandidates.size(); RIdx < REnd;
           ++RIdx) {
        Value *V = RawCandidates[RIdx];
        auto *Def = dyn_cast<Instruction>(V);
        unsigned DefNo = None;
        if (Def) {
          auto DefIt = BlockNo.find(Def->getParent());
          if (DefIt == BlockNo.end())
            continue;
          DefNo = DefIt->second;
        }
        auto touch = [&](unsigned No) {
          if (TouchedBy[No] == RIdx)
            return;
          TouchedBy[No] = RIdx;
          Touched.push_back(No);
        };
        auto liveIn = [&](unsigned No) {
          if (No == DefNo || LiveInOf[No] == RIdx)
            return;
          LiveInOf[No] = RIdx;
          touch(No);
          Work.push_back(No);
        };
        auto liveOnEdge = [&](BasicBlock *Pred, BasicBlock *Succ) {
          auto PredIt = BlockNo.find(Pred);
          if (PredIt == BlockNo.end())
            return;
          unsigned No = PredIt->second;
          LiveOutOf[No] = RIdx;
          if (auto *II = dyn_cast<InvokeInst>(Pred->getTerminator())) {
            if (II->getNormalDest() == Succ)
              NormalEdgeOf[No] = RIdx;
            if (II->getUnwindDest() == Succ)
              UnwindEdgeOf[No] = RIdx;
          }
          touch(No);
          liveIn(No);
        };

        for (Use &U : V->uses()) {
          auto *UI = dyn_cast<Instruction>(U.getUser());
          if (!UI)
            continue;
          auto UseIt = BlockNo.find(UI->getParent());
          if (UseIt == BlockNo.end() || UI->getFunction() != &F)
            continue;
          if (auto *PN = dyn_cast<PHINode>(UI)) {
            liveOnEdge(PN->getIncomingBlock(U), PN->getParent());
            continue;
          }
          unsigned No = UseIt->second;
          if (LastUseOf[No] != RIdx || LastUse[No]->comesBefore(UI)) {
            LastUseOf[No] = RIdx;
            LastUse[No] = UI;
          }
          touch(No);
          liveIn(No);
        }
        while (!Work.empty()) {
          BasicBlock *BB = Blocks[Work.pop_back_val()];
          for (BasicBlock *Pred : predecessors(BB))
            liveOnEdge(Pred, BB);
        }

        for (unsigned No : Touched) {
          auto [First, Last] = BlockSPs[No];
          if (First == Last)
            continue;
          const bool LiveIn = LiveInOf[No] == RIdx;
          const bool LiveOut = LiveOutOf[No] == RIdx;
          Instruction *Tail = LastUseOf[No] == RIdx ? LastUse[No] : nullptr;
          for (unsigned SP = First; SP != Last; ++SP) {
            CallBase *CB = SPInfos[SP].CB;
            if (CB == V)
              continue;
            if (!LiveIn && !(No == DefNo && Def &&
                             (isa<PHINode>(Def) || Def->comesBefore(CB)))) {
              continue;
            }
            bool Normal, Unwind = false;
            if (isa<InvokeInst>(CB)) {
              Normal = NormalEdgeOf[No] == RIdx;
              Unwind = UnwindEdgeOf[No] == RIdx;
            } else {
              Normal = LiveOut || (Tail && CB->comesBefore(Tail));
            }
            if ((!Normal && !Unwind) || !dominatesSP(V, CB))
              continue;
            if (PinnedRawVals[CB].insert(V).second) {
              RawArgPins[CB].push_back(createRawSelfPin(V, CB));
              Stats.LiveRawPins++;
            }
          }
        }
        Touched.clear();
      }
    }
  }

  // 3. Complete each live set with the bases and the pins.
  for (SPInfo &Info : SPInfos) {
    CallBase *CB = Info.CB;
    if (!isa<InvokeInst>(CB)) Info.AllLive = Info.NormalLive;
    // Populate LiveIdx for deduplicated AllLive entries.
    for (size_t i = 0; i < Info.AllLive.size(); ++i) {
      Info.LiveIdx.try_emplace(Info.AllLive[i], static_cast<unsigned>(i));
    }
    // Append any resolved base pointers missing from AllLive.
    SmallDenseMap<Value *, Value *, 16> BaseOf;
    for (size_t i = 0; i < Info.AllLive.size(); ++i) {
      Value *V = Info.AllLive[i];
      Value *B = resolveBasePointer(V, BaseCache, KnownNonPure, BaseNodes);
      if (!B || isa<Constant>(B) || !dominatesSP(B, CB)) {
        if (B && !isa<Constant>(B) && !dominatesSP(B, CB)) {
          Stats.NonDomBaseFallback++;
          if (debugNonDomEnabled() && Stats.NonDomBaseFallback <= 25) {
            errs() << "[HelixSP NonDomBase] fn=" << F.getName()
                   << "\n  val=" << *V
                   << "\n  base=" << *B
                   << "\n  sp=" << *CB << "\n";
          }
        }
        B = V;
      }
      if (!Info.LiveIdx.count(B)) {
        unsigned NewIdx = Info.AllLive.size();
        Info.AllLive.push_back(B);
        Info.LiveIdx[B] = NewIdx;
      }
      if (B != V) BaseOf[V] = B;
    }
    // A base has to be relocated wherever a value derived from it is, even when
    // nothing else reads it: the next statepoint that keeps the derived value
    // names the base again, and the collector moves the derived value by the
    // distance between the base it finds there and the new address.
    auto addBases = [&](SmallVectorImpl<Value *> &Live) {
      SmallPtrSet<Value *, 16> Seen(Live.begin(), Live.end());
      for (size_t i = 0; i < Live.size(); ++i) {
        auto It = BaseOf.find(Live[i]);
        if (It != BaseOf.end() && Seen.insert(It->second).second) {
          Live.push_back(It->second);
        }
      }
    };
    addBases(Info.NormalLive);
    addBases(Info.UnwindLive);
    if (auto PinIt = RawArgPins.find(CB); PinIt != RawArgPins.end()) {
      for (Instruction *Pin : PinIt->second) {
        Info.LiveIdx[Pin] = static_cast<unsigned>(Info.AllLive.size());
        Info.AllLive.push_back(Pin);
        Info.Pins.push_back(Pin);
      }
    }
  }

  // Track all replacement definitions per original GC value for SSAUpdater.
  // Kept in insertion order, so that the output does not depend on where
  // the values happen to sit in memory.
  MapVector<Value *, SmallVector<std::pair<BasicBlock *, Value *>, 4>> ReplDefs;
  SmallVector<CallInst *, 32> EmittedRelocs;

  LLVMContext &Ctx = M.getContext();
  Type *I32 = Type::getInt32Ty(Ctx);
  Type *I64 = Type::getInt64Ty(Ctx);
  PointerType *PtrAS0 = PointerType::get(Ctx, 0);
  PointerType *PtrAS1 = PointerType::get(Ctx, 1);

  Function *SPDecl = getIntrinsicDecl(
      &M, Intrinsic::experimental_gc_statepoint, {PtrAS0});
  Function *RelocDecl = getIntrinsicDecl(
      &M, Intrinsic::experimental_gc_relocate, {PtrAS1});

  // Defer erasing original calls until after SSAUpdater finishes so no
  // Value* keys in ReplDefs ever dangle.
  SmallVector<CallBase *, 16> ToErase;
  DenseMap<Value *, Value *> ReplacedCalls;

  for (SPInfo &Info : SPInfos) {
    auto mapReplaced = [&](Value *V) -> Value * {
      if (auto RIt = ReplacedCalls.find(V); RIt != ReplacedCalls.end()) {
        return RIt->second;
      }
      return V;
    };

    CallBase *CB = Info.CB;
    FunctionType *CalleeFTy = CB->getFunctionType();
    Value *CalleeOp = mapReplaced(CB->getCalledOperand());
    // A statepoint takes its callee as a plain pointer. Codegen calls a
    // method that no reachable class implements through a null of the GC
    // address space, which would leave a statepoint the verifier rejects.
    if (CalleeOp->getType() != PtrAS0) {
      if (isa<ConstantPointerNull>(CalleeOp)) {
        CalleeOp = ConstantPointerNull::get(PtrAS0);
      } else {
        IRBuilder<> CastB(CB);
        CalleeOp = CastB.CreateAddrSpaceCast(CalleeOp, PtrAS0);
      }
      Stats.CalleeAddrSpaceFixed++;
    }
    SmallVector<Value *, 16> CallArgs;
    CallArgs.reserve(CB->arg_size() + 1);
    for (Value *A : CB->args()) CallArgs.push_back(mapReplaced(A));

    if (CalleeFTy->isVarArg() && !CB->getType()->isVoidTy()) {
      VarArgThunkResult Thunk =
          createVarArgThunk(M, F, CB, CalleeOp, CalleeFTy, VarArgThunkCounter);
      if (Thunk.ThunkFn) {
        if (Thunk.IsIndirect) {
          CallArgs.push_back(CalleeOp);
        }
        CalleeOp = Thunk.ThunkFn;
        CalleeFTy = Thunk.ThunkFTy;
        Stats.VarargThunksEmitted++;
      }
    }

    SmallVector<Value *, 16> SPArgs;
    SPArgs.push_back(ConstantInt::get(I64, kStatepointID));
    SPArgs.push_back(ConstantInt::get(I32, 0)); // numPatchBytes
    SPArgs.push_back(CalleeOp);
    SPArgs.push_back(ConstantInt::get(I32, CallArgs.size()));
    SPArgs.push_back(ConstantInt::get(I32, 0)); // flags
    for (Value *A : CallArgs) SPArgs.push_back(A);
    SPArgs.push_back(ConstantInt::get(I32, 0)); // numTransitionArgs
    SPArgs.push_back(ConstantInt::get(I32, 0)); // numDeoptArgs

    SmallVector<OperandBundleDef, 2> Bundles;
    if (auto It = SlotWords.find(CB); It != SlotWords.end()) {
      SmallVector<Value *, 8> Words;
      for (const helix::RawStackSlots::Words &W : It->second) {
        Words.push_back(W.Slot);
        Words.push_back(ConstantInt::get(I64, W.Offset));
        Words.push_back(ConstantInt::get(I64, W.Count));
      }
      Bundles.emplace_back("deopt", Words);
    }
    if (!Info.AllLive.empty()) {
      SmallVector<Value *, 8> LiveMapped;
      LiveMapped.reserve(Info.AllLive.size());
      for (Value *V : Info.AllLive) LiveMapped.push_back(mapReplaced(V));
      Bundles.emplace_back("gc-live", LiveMapped);
    }

    CallBase *StatepointInst = nullptr;
    Instruction *ResultInsertPt = nullptr;
    BasicBlock *NormalRelocBB = nullptr;
    Instruction *NormalRelocPt = nullptr;
    BasicBlock *UnwindRelocBB = nullptr;
    Instruction *UnwindRelocPt = nullptr;

    if (auto *II = dyn_cast<InvokeInst>(CB)) {
      BasicBlock *OrigBB = II->getParent();
      BasicBlock *NormDest = II->getNormalDest();
      BasicBlock *UnwDest = II->getUnwindDest();
      // If NormDest has multiple predecessors, split the normal edge so
      // gc.result and gc.relocate stay in a single-pred block.
      // Match upstream RewriteStatepointsForGC.cpp normalizeForInvokeSafepoint:
      // split multi-predecessor normal dest AND fold single-entry PHINodes so
      // gc.result / gc.relocate run before any use in NormDest.
      if (!NormDest->getSinglePredecessor()) {
        NormDest = SplitEdge(OrigBB, NormDest);
      }
      FoldSingleEntryPHINodes(NormDest);
      IRBuilder<> B(II);
      auto *InvSP = B.CreateInvoke(SPDecl, NormDest, UnwDest, SPArgs, Bundles,
                                   "statepoint_token");
      copyStatepointAttrs(InvSP, CB, CalleeFTy, Ctx);
      StatepointInst = InvSP;
      NormalRelocBB = NormDest;
      NormalRelocPt = &*NormDest->getFirstInsertionPt();
      ResultInsertPt = NormalRelocPt;
      UnwindRelocBB = UnwDest;
      UnwindRelocPt = &*UnwDest->getFirstInsertionPt();
    } else {
      IRBuilder<> B(CB);
      auto *CallSP =
          B.CreateCall(SPDecl, SPArgs, Bundles, "statepoint_token");
      copyStatepointAttrs(CallSP, CB, CalleeFTy, Ctx);
      StatepointInst = CallSP;
      NormalRelocBB = CB->getParent();
      ResultInsertPt = CB->getNextNode();
      NormalRelocPt = ResultInsertPt;
    }

    Stats.StatepointsEmitted++;

    // Rewrite return value via llvm.experimental.gc.result.* if non-void.
    if (!CB->getType()->isVoidTy()) {
      Function *ResDecl = getIntrinsicDecl(
          &M, Intrinsic::experimental_gc_result, {CB->getType()});
      IRBuilder<> RB(ResultInsertPt);
      CallInst *ResVal =
          RB.CreateCall(ResDecl, {StatepointInst}, CB->getName());
      ReplacedCalls[CB] = ResVal;
      CB->replaceAllUsesWith(ResVal);
    }

    auto emitRelocsAt = [&](BasicBlock *BB, Instruction *InsertPt,
                            Value *Token,
                            const SmallVector<Value *, 8> &LiveVals,
                            bool IsUnwind) {
      if (LiveVals.empty()) return;
      IRBuilder<> RB(InsertPt);
      for (Value *V : LiveVals) {
        Value *Base = resolveBasePointer(V, BaseCache, KnownNonPure, BaseNodes);
        if (!Base || !Info.LiveIdx.count(Base)) Base = V;
        unsigned BaseIdx = Info.LiveIdx[Base];
        unsigned DerIdx = Info.LiveIdx[V];
        CallInst *Reloc = RB.CreateCall(
            RelocDecl,
            {Token, ConstantInt::get(I32, BaseIdx),
             ConstantInt::get(I32, DerIdx)},
            V->getName() + (IsUnwind ? ".ureloc" : ".reloc"));
        Reloc->setCallingConv(CallingConv::Cold);
        ReplDefs[V].push_back({BB, Reloc});
        EmittedRelocs.push_back(Reloc);
        Stats.RelocatesEmitted++;
        if (IsUnwind) Stats.UnwindRelocsEmitted++;
      }
    };

    emitRelocsAt(NormalRelocBB, NormalRelocPt, StatepointInst, Info.NormalLive,
                 false);
    // A pin is a root of its own: it names itself as its base, which is what
    // makes the stack map record it. The relocated value is never read, and
    // these calls are kept out of the pruning of unused relocations below.
    for (Instruction *Pin : Info.Pins) {
      unsigned Idx = Info.LiveIdx[Pin];
      IRBuilder<> RB(NormalRelocPt);
      CallInst *Reloc = RB.CreateCall(
          RelocDecl,
          {StatepointInst, ConstantInt::get(I32, Idx),
           ConstantInt::get(I32, Idx)},
          "helix.pin.reloc");
      Reloc->setCallingConv(CallingConv::Cold);
      helix::markPinRelocation(Reloc);
    }
    // Emit gc.relocate on invoke unwind edges by converting unused
    // `landingpad { ptr, i32 }` to `landingpad token`, matching LLVM's
    // RewriteStatepointsForGC.cpp (makeStatepointExplicitImpl) and Scala Native's
    // HelixEhCompat.scala. Previously skipping unwind relocations left
    // GC pointers stale in catch handlers after STW GC during throwing invokes.
    if (UnwindRelocBB && !Info.UnwindLive.empty()) {
      LandingPadInst *LPI = UnwindRelocBB->getLandingPadInst();
      if (LPI && !LPI->getType()->isTokenTy() && LPI->use_empty()) {
        LandingPadInst *TokLP = LandingPadInst::Create(
            Type::getTokenTy(Ctx), LPI->getNumClauses(),
            LPI->getName() + ".tok", LPI);
        TokLP->setCleanup(LPI->isCleanup());
        for (unsigned ci = 0, ce = LPI->getNumClauses(); ci < ce; ++ci) {
          TokLP->addClause(LPI->getClause(ci));
        }
        LPI->eraseFromParent();
        LPI = TokLP;
        UnwindRelocPt = &*UnwindRelocBB->getFirstInsertionPt();
      }
      if (LPI && LPI->getType()->isTokenTy()) {
        emitRelocsAt(UnwindRelocBB, UnwindRelocPt, LPI, Info.UnwindLive, true);
      } else {
        Stats.UnwindLPSkippedUsed++;
        report_fatal_error(
            Twine("HelixStatepointPlugin: cannot relocate ") +
            Twine(Info.UnwindLive.size()) +
            " live GC reference(s) on unwind edge of function '" +
            F.getName() + "' into used non-token landingpad '" +
            (LPI ? LPI->getName() : StringRef("<missing>")) + "'");
      }
    }

    ToErase.push_back(CB);
  }

  // 4. Rewrite uses of relocated values cleanly via SSAUpdater.
  for (auto &Entry : ReplDefs) {
    Value *Orig = Entry.first;
    if (auto RIt = ReplacedCalls.find(Orig); RIt != ReplacedCalls.end()) {
      Orig = RIt->second;
    }
    auto &Defs = Entry.second;
    if (Defs.empty()) continue;

    SmallVector<Use *, 16> UsesToRewrite;
    for (Use &U : Orig->uses()) {
      Instruction *User = dyn_cast<Instruction>(U.getUser());
      if (!User) continue;
      if (isa<GCRelocateInst>(User)) continue;
      UsesToRewrite.push_back(&U);
    }
    if (UsesToRewrite.empty()) continue;

    // Compute the exact last gc.relocate in each BB via comesBefore().
    // Note: an invoke's gc.relocate is inserted at the top of its NormalDest
    // (a different BB from the invoke itself), so Defs arrival order does NOT
    // match intra-block instruction order when NormalDest also has safepoints.
    SmallDenseMap<BasicBlock *, Value *, 8> LastRelocInBB;
    SmallDenseMap<BasicBlock *, SmallVector<Instruction *, 4>, 8> AllRelocsInBB;
    for (auto &Pair : Defs) {
      if (auto *RI = dyn_cast<Instruction>(Pair.second)) {
        AllRelocsInBB[Pair.first].push_back(RI);
        auto It = LastRelocInBB.find(Pair.first);
        if (It == LastRelocInBB.end()) {
          LastRelocInBB[Pair.first] = RI;
        } else if (auto *PrevRI = dyn_cast<Instruction>(It->second)) {
          if (PrevRI->comesBefore(RI)) {
            It->second = RI;
          }
        }
      } else {
        LastRelocInBB.try_emplace(Pair.first, Pair.second);
      }
    }

    BasicBlock *DefBB = nullptr;
    if (auto *OrigI = dyn_cast<Instruction>(Orig)) {
      DefBB = OrigI->getParent();
    } else {
      DefBB = &F.getEntryBlock();
    }

    SSAUpdater Updater;
    Updater.Initialize(Orig->getType(), Orig->getName());
    Updater.AddAvailableValue(DefBB, Orig);
    for (auto &KV : LastRelocInBB) {
      Updater.AddAvailableValue(KV.first, KV.second);
    }

    for (Use *U : UsesToRewrite) {
      auto *User = dyn_cast<Instruction>(U->getUser());
      if (!User || !User->getParent()) continue;
      if (isa<GCRelocateInst>(User)) continue;
      BasicBlock *UseBB = User->getParent();
      if (isa<PHINode>(User)) {
        auto *PN = cast<PHINode>(User);
        BasicBlock *IncBB = PN->getIncomingBlock(*U);
        if (IncBB && IncBB != &F.getEntryBlock() && pred_empty(IncBB)) continue;
        auto It = LastRelocInBB.find(IncBB);
        if (It != LastRelocInBB.end()) {
          U->set(It->second);
        } else if (IncBB != DefBB) {
          Updater.RewriteUse(*U);
        }
        continue;
      }
      auto BBIt = AllRelocsInBB.find(UseBB);
      if (BBIt != AllRelocsInBB.end()) {
        Instruction *Best = nullptr;
        for (Instruction *RI : BBIt->second) {
          if (RI->comesBefore(User)) {
            if (!Best || Best->comesBefore(RI)) Best = RI;
          }
        }
        if (Best) {
          U->set(Best);
          continue;
        }
      }
      if (UseBB == DefBB || UseBB == &F.getEntryBlock() || pred_empty(UseBB)) {
        continue;
      }
      Updater.RewriteUse(*U);
    }
  }

  // 5. Prune dead gc.relocate instructions (zero uses after SSAUpdater).
  for (CallInst *RI : EmittedRelocs) {
    if (RI->use_empty()) {
      RI->eraseFromParent();
      Stats.DeadRelocsPruned++;
    }
  }

  // 6. Erase replaced original calls now that all rewriting is complete.
  for (CallBase *CB : ToErase) {
    if (!CB->use_empty()) {
      errs() << "[HelixSP BUG] Non-empty uses before erase in " << F.getName()
             << ": " << *CB << "\n";
    }
    CB->eraseFromParent();
  }
  if (std::getenv("HELIX_SP_VERIFY")) {
    if (verifyFunction(F, &errs())) {
      errs() << "[HelixSP VERIFY FAIL] fn=" << F.getName() << "\n";
    }
  }
}

// =============================================================================
// Loop poll strip-mining
// =============================================================================
//
// The Scala backend emits a GC poll (`call void @scalanative_GC_yield()`) on
// every backward jump so that a thread reaches a safepoint in bounded time.
// In a small loop the call costs more than the body, and because the poll is a
// safepoint nothing can be hoisted over it: array lengths are reloaded, bounds
// checks stay, and the loop vectorizer gives up.
//
// For an innermost loop whose only calls are polls this pass keeps the bound
// on the time to a safepoint but pays for the poll once per chunk:
//
//     preheader -> chunk -> header ... latch -+-> exit
//                    ^         ^______________|
//                    |                        v (chunk full, loop not done)
//                    +------- poll <----------+
//
// The inner loop has no safepoint, so it is optimized like a loop in a program
// that never polls; the poll and every relocation it implies sit on the outer
// back edge. A chunk is at most `GC_HELIX_LOOP_POLL_STRIDE` iterations (default
// 1024, `0` or `1` turns the pass off) and is cut down for large bodies so
// that one chunk stays within a fixed instruction budget. A loop whose trip
// count is known to fit in one chunk just loses its polls: the polls of the
// enclosing loop and of the calls that lead here already bound it.
//
// A loop that loads references takes a chunk of one iteration while the
// collector moves objects, because each load may then copy one. The rest of the
// time it runs without load barriers, see HelixBarrierLoops.h.
//
// The pass runs late in the function simplification pipeline. It rotates the
// candidate loops that are still top-tested, so that the chunk test can be
// folded into the loop's own exit test, and reruns the few loop cleanups that
// the poll had blocked on the functions it changed. In loops that cannot reach
// a safepoint it also computes element addresses from a raw base (see below).
// It only touches functions compiled for the statepoint GC strategy, so
// runtime C code that polls in a wait loop is left alone.

static constexpr const char *kGCYieldName = "scalanative_GC_yield";
static constexpr unsigned kLoopPollDefaultStride = 1024;
static constexpr unsigned kLoopPollMinStride = 16;
static constexpr unsigned kLoopPollChunkBudget = 8192;
static constexpr uint64_t kLoopPollMaxInlineMemOp = 256;

static std::atomic<unsigned> gLoopPollsStripMined{0};
static std::atomic<unsigned> gLoopPollsDropped{0};
static std::atomic<unsigned> gLoopRawAddresses{0};
static std::atomic<unsigned> gBarrierLoops{0};
static std::atomic<unsigned> gRangeChecksRemoved{0};
static std::atomic<unsigned> gRangeCheckCopies{0};

static unsigned loopPollMaxStride() {
  static int Cached = -1;
  if (Cached < 0) {
    long V = kLoopPollDefaultStride;
    if (const char *Env = std::getenv("GC_HELIX_LOOP_POLL_STRIDE")) {
      char *End = nullptr;
      long Parsed = std::strtol(Env, &End, 10);
      if (End != Env && *End == '\0' && Parsed >= 0) V = Parsed;
    }
    Cached = static_cast<int>(std::min<long>(V, 1 << 20));
  }
  return static_cast<unsigned>(Cached);
}

static bool isLoopPoll(const Instruction &I) {
  const auto *CI = dyn_cast<CallInst>(&I);
  if (!CI || CI->isInlineAsm()) return false;
  const Function *Callee = CI->getCalledFunction();
  return Callee && Callee->getName() == kGCYieldName;
}

static bool barrierLoopsEnabled() {
  static const bool Enabled = [] {
    const char *Env = std::getenv("HELIX_SP_BARRIER_LOOPS");
    return !Env || StringRef(Env) != "0";
  }();
  return Enabled;
}

// Calls that neither reach a safepoint nor run for an unbounded time.
static bool isBoundedNonSafepointCall(const CallBase &CB) {
  if (CB.isInlineAsm()) {
    // The backend only emits empty inline asm: value barriers and fences.
    return cast<InlineAsm>(CB.getCalledOperand())->getAsmString().empty();
  }
  if (const auto *MI = dyn_cast<MemIntrinsic>(&CB)) {
    const auto *Len = dyn_cast<ConstantInt>(MI->getLength());
    return Len && Len->getZExtValue() <= kLoopPollMaxInlineMemOp;
  }
  if (isa<IntrinsicInst>(&CB)) return true;
  const Function *Callee = CB.getCalledFunction();
  if (helix::isLoadBarrier(Callee) || helix::isSatbBarrier(Callee)) {
    return barrierLoopsEnabled();
  }
  return isLateHelper(Callee);
}

struct PollLoop {
  BasicBlock *Preheader = nullptr;
  BasicBlock *Header = nullptr;
  BasicBlock *Latch = nullptr;
  SmallVector<CallInst *, 2> Polls;
  // Iterations per chunk; 0 when the polls are simply removed.
  unsigned Stride = 0;
  // The latch ends in an exit test: one way back to the header, one way out.
  bool LatchExits = false;
  // A load of the flag that says whether objects move, in a loop with load
  // barriers.
  const LoadInst *MovingFlag = nullptr;
  // See `helix::Carried`.
  SmallVector<PHINode *, 2> StateFields;
};

// Whether a way around `L` leads back to it without a poll. A method that calls
// itself at its end in two places is two loops with one header, and the outer
// one relies on the poll of the inner one. Polls in other innermost loops can
// move too, so they do not count.
static bool comesBackWithoutPoll(const Loop &L, const LoopInfo &LI) {
  if (!L.getParentLoop()) return false;
  const Loop *Outermost = L.getOutermostLoop();
  SmallVector<BasicBlock *, 8> Work;
  SmallPtrSet<const BasicBlock *, 16> Seen;
  const auto Visit = [&](BasicBlock *BB) {
    if (Outermost->contains(BB) && Seen.insert(BB).second) Work.push_back(BB);
  };
  SmallVector<BasicBlock *, 4> Exits;
  L.getExitBlocks(Exits);
  for (BasicBlock *BB : Exits) Visit(BB);
  while (!Work.empty()) {
    BasicBlock *BB = Work.pop_back_val();
    if (BB == L.getHeader()) return true;
    if (!LI.getLoopFor(BB)->isInnermost() && any_of(*BB, isLoopPoll)) continue;
    for (BasicBlock *Succ : successors(BB)) Visit(Succ);
  }
  return false;
}

static bool collectPollLoop(Loop &L, const LoopInfo &LI, ScalarEvolution &SE,
                            unsigned MaxStride, PollLoop &Out) {
  if (!L.isInnermost() || !L.isLoopSimplifyForm()) return false;
  BasicBlock *H = L.getHeader();
  BasicBlock *P = L.getLoopPreheader();
  BasicBlock *T = L.getLoopLatch();
  if (!P || !T || H->isEHPad() || pred_size(H) != 2) return false;
  auto *LatchBr = dyn_cast<BranchInst>(T->getTerminator());
  if (!LatchBr || !isa<BranchInst>(P->getTerminator())) return false;

  uint64_t Size = 0;
  bool LoadBarriers = false, SatbBarriers = false;
  for (BasicBlock *BB : L.blocks()) {
    for (Instruction &I : *BB) {
      if (I.isDebugOrPseudoInst()) continue;
      ++Size;
      if (helix::isMovingFlagLoad(&I)) Out.MovingFlag = cast<LoadInst>(&I);
      const auto *CB = dyn_cast<CallBase>(&I);
      if (!CB) continue;
      if (isLoopPoll(I)) {
        Out.Polls.push_back(cast<CallInst>(&I));
        continue;
      }
      if (!isBoundedNonSafepointCall(*CB)) return false;
      const bool Satb = helix::isSatbBarrier(CB->getCalledFunction());
      if (isa<MemIntrinsic>(CB) || Satb) Size += kLoopPollMaxInlineMemOp / 8;
      SatbBarriers |= Satb;
      LoadBarriers |= helix::isLoadBarrier(CB->getCalledFunction());
    }
  }
  if (Out.Polls.empty() || comesBackWithoutPoll(L, LI)) return false;
  if (!LoadBarriers) Out.MovingFlag = nullptr;
  else if (!Out.MovingFlag || !helix::endIsKnown(L, SE)) return false;
  helix::Carried Values;
  if (!Values.run(L, Out.Polls, LoadBarriers || SatbBarriers)) return false;
  Out.StateFields = std::move(Values.StateFields);

  unsigned Stride = MaxStride;
  while (Stride > kLoopPollMinStride && Stride * Size > kLoopPollChunkBudget) {
    Stride >>= 1;
  }
  if (Stride < 2) return false;

  Out.Preheader = P;
  Out.Header = H;
  Out.Latch = T;
  unsigned MaxTrips = SE.getSmallConstantMaxTripCount(&L);
  // While objects move, each trip can have to copy one.
  unsigned FewTrips = LoadBarriers ? 4 : Stride;
  Out.Stride = (MaxTrips != 0 && MaxTrips <= FewTrips) ? 0 : Stride;
  if (LatchBr->isConditional()) {
    BasicBlock *S0 = LatchBr->getSuccessor(0), *S1 = LatchBr->getSuccessor(1);
    Out.LatchExits = S0 != S1 && !L.contains(S0 == H ? S1 : S0);
  }
  return true;
}

static void stripMinePollLoop(Function &F, PollLoop &PL) {
  CallInst *Poll = PL.Polls.front();
  for (unsigned I = 1, E = PL.Polls.size(); I != E; ++I) {
    PL.Polls[I]->eraseFromParent();
  }
  if (PL.Stride == 0) {
    Poll->eraseFromParent();
    ++gLoopPollsDropped;
    return;
  }
  ++gLoopPollsStripMined;

  LLVMContext &Ctx = F.getContext();
  BasicBlock *P = PL.Preheader, *H = PL.Header, *T = PL.Latch;
  DebugLoc DL = Poll->getDebugLoc();
  auto *LatchBr = cast<BranchInst>(T->getTerminator());

  BasicBlock *Chunk = BasicBlock::Create(Ctx, "helix.poll.chunk", &F, H);
  BasicBlock *PollBB =
      BasicBlock::Create(Ctx, "helix.poll.latch", &F, T->getNextNode());

  // preheader -> chunk -> header, and poll -> chunk as the outer back edge.
  P->getTerminator()->replaceSuccessorWith(H, Chunk);
  IRBuilder<> ChunkB(Chunk);
  ChunkB.SetCurrentDebugLocation(DL);
  BranchInst *ChunkBr = ChunkB.CreateBr(H);
  Poll->removeFromParent();
  IRBuilder<> PollB(PollBB);
  PollB.Insert(Poll);
  PollB.SetCurrentDebugLocation(DL);
  PollB.CreateBr(Chunk);

  ChunkB.SetInsertPoint(ChunkBr);
  // Every value the loop carries is carried by the chunk loop as well, but for
  // the fields of the state record: a chunk reads them again.
  for (PHINode &PN : H->phis()) {
    if (is_contained(PL.StateFields, &PN)) continue;
    int FromP = PN.getBasicBlockIndex(P);
    int FromT = PN.getBasicBlockIndex(T);
    PHINode *Outer = ChunkB.CreatePHI(PN.getType(), 2, PN.getName() + ".chunk");
    Outer->addIncoming(PN.getIncomingValue(FromP), P);
    Outer->addIncoming(PN.getIncomingValue(FromT), PollBB);
    PN.setIncomingValue(FromP, Outer);
    PN.setIncomingBlock(FromP, Chunk);
  }
  for (PHINode *PN : PL.StateFields) {
    Instruction *Load =
        cast<LoadInst>(PN->getIncomingValueForBlock(T))->clone();
    ChunkB.Insert(Load, PN->getName());
    PN->replaceAllUsesWith(Load);
    PN->eraseFromParent();
  }

  Type *CountTy = Type::getInt32Ty(Ctx);
  Constant *Stride = ConstantInt::get(CountTy, PL.Stride);
  IRBuilder<> HeaderB(H, H->begin());
  HeaderB.SetCurrentDebugLocation(DL);
  PHINode *Count = HeaderB.CreatePHI(CountTy, 2, "helix.poll.count");
  Value *First = ConstantInt::get(CountTy, 0);
  if (PL.MovingFlag) {
    Value *Flag = helix::readMovingFlag(
        ChunkB, *F.getParent(),
        PL.MovingFlag->getMetadata(LLVMContext::MD_tbaa));
    First = ChunkB.CreateSelect(ChunkB.CreateIsNotNull(Flag),
                                ConstantInt::get(CountTy, PL.Stride - 1),
                                First, "helix.poll.first");
  }
  Count->addIncoming(First, Chunk);

  if (PL.LatchExits) {
    // Fold the chunk test into the exit test so the inner loop gains no exit,
    // then tell the two reasons apart outside of it. With two exits a value
    // such as a running sum leaves the loop in two forms, which the loop
    // vectorizer does not accept as a reduction.
    bool HeaderOnTrue = LatchBr->getSuccessor(0) == H;
    BasicBlock *Exit = LatchBr->getSuccessor(HeaderOnTrue ? 1 : 0);
    Value *Cond = LatchBr->getCondition();
    BasicBlock *Split = BasicBlock::Create(Ctx, "helix.poll.split", &F, PollBB);
    IRBuilder<> LatchB(LatchBr);
    Value *Next = LatchB.CreateAdd(Count, ConstantInt::get(CountTy, 1),
                                   "helix.poll.count.next", /*HasNUW=*/true,
                                   /*HasNSW=*/true);
    Value *Both =
        HeaderOnTrue
            ? LatchB.CreateAnd(Cond, LatchB.CreateICmpULT(Next, Stride))
            : LatchB.CreateOr(Cond, LatchB.CreateICmpUGE(Next, Stride));
    LatchBr->setCondition(Both);
    LatchBr->setSuccessor(HeaderOnTrue ? 1 : 0, Split);
    IRBuilder<> SplitB(Split);
    SplitB.SetCurrentDebugLocation(LatchBr->getDebugLoc());
    if (HeaderOnTrue) SplitB.CreateCondBr(Cond, PollBB, Exit);
    else SplitB.CreateCondBr(Cond, Exit, PollBB);
    Exit->replacePhiUsesWith(T, Split);
    Count->addIncoming(Next, T);
    return;
  }

  // A loop that could not be rotated: count on the back edge and leave the
  // exits as they are.
  BasicBlock *BackEdge =
      BasicBlock::Create(Ctx, "helix.poll.backedge", &F, PollBB);
  LatchBr->replaceSuccessorWith(H, BackEdge);
  H->replacePhiUsesWith(T, BackEdge);
  IRBuilder<> BackB(BackEdge);
  BackB.SetCurrentDebugLocation(DL);
  Value *Next = BackB.CreateAdd(Count, ConstantInt::get(CountTy, 1),
                                "helix.poll.count.next", /*HasNUW=*/true,
                                /*HasNSW=*/true);
  BranchInst *BackBr =
      BackB.CreateCondBr(BackB.CreateICmpUGE(Next, Stride), PollBB, H);
  if (MDNode *LoopID = LatchBr->getMetadata(LLVMContext::MD_loop)) {
    BackBr->setMetadata(LLVMContext::MD_loop, LoopID);
    LatchBr->setMetadata(LLVMContext::MD_loop, nullptr);
  }
  Count->addIncoming(Next, BackEdge);
}

// Addresses in loops that cannot reach a safepoint
// -----------------------------------------------------------------------------
//
// The backend addresses an array element as
//
//     %p = getelementptr T, ptr addrspace(1) %array, i32 0, i32 1, i32 %i
//     %a = addrspacecast ptr addrspace(1) %p to ptr
//
// so that the arithmetic stays on the managed pointer and only the final
// address is raw. Scalar evolution does not look through an address space
// cast, so the loop vectorizer sees every access as a load from an unrelated
// address: without a hardware gather it gives up, with one it gathers what is
// a plain run of consecutive elements.
//
// Inside an innermost loop with no safepoint, and for a base that does not
// change in the loop, the two steps are swapped: the base is cast once in the
// preheader and the element address is computed from the raw base, which is
// the form the vectorizer recognizes as consecutive. Later passes may move the
// raw base across a safepoint outside of the loop; `rematDerivedRawPtrs`
// recomputes it from the managed pointer in front of each use, as it already
// does for the raw field addresses that loop invariant code motion hoists.

static bool loopRawAddressesEnabled() {
  static int Cached = -1;
  if (Cached < 0) {
    const char *Env = std::getenv("GC_HELIX_LOOP_RAW_ADDRESSES");
    StringRef V(Env ? Env : "");
    Cached = (V == "0" || V.equals_insensitive("false")) ? 0 : 1;
  }
  return Cached == 1;
}

static bool rangeChecksEnabled() {
  static const bool Enabled = [] {
    const char *Env = std::getenv("HELIX_SP_RANGE_CHECKS");
    return !Env || StringRef(Env) != "0";
  }();
  return Enabled;
}

static bool isSafepointFreeLoop(const Loop &L) {
  for (const BasicBlock *BB : L.blocks()) {
    for (const Instruction &I : *BB) {
      if (const auto *CB = dyn_cast<CallBase>(&I)) {
        if (!isBoundedNonSafepointCall(*CB)) return false;
      }
    }
  }
  return true;
}

static unsigned useRawBaseForLoopAddresses(Loop &L) {
  BasicBlock *P = L.getLoopPreheader();
  if (!P || !L.isInnermost() || !isSafepointFreeLoop(L)) return 0;

  SmallVector<AddrSpaceCastInst *, 8> Work;
  for (BasicBlock *BB : L.blocks()) {
    for (Instruction &I : *BB) {
      auto *ASC = dyn_cast<AddrSpaceCastInst>(&I);
      if (!ASC || !isGCPtrType(ASC->getSrcTy()) ||
          !ASC->getDestTy()->isPointerTy() ||
          ASC->getDestTy()->getPointerAddressSpace() != 0) {
        continue;
      }
      auto *GEP = dyn_cast<GetElementPtrInst>(ASC->getPointerOperand());
      if (!GEP || !L.contains(GEP)) continue;
      auto *BaseI = dyn_cast<Instruction>(GEP->getPointerOperand());
      if (BaseI && L.contains(BaseI)) continue;
      // Only addresses that are read or written right here, in the loop.
      bool OnlyMemoryUses = !ASC->use_empty();
      for (const Use &U : ASC->uses()) {
        const auto *UI = cast<Instruction>(U.getUser());
        unsigned Op = U.getOperandNo();
        bool IsAddress =
            (isa<LoadInst>(UI) && Op == LoadInst::getPointerOperandIndex()) ||
            (isa<StoreInst>(UI) && Op == StoreInst::getPointerOperandIndex());
        if (!IsAddress || !L.contains(UI)) {
          OnlyMemoryUses = false;
          break;
        }
      }
      if (OnlyMemoryUses) Work.push_back(ASC);
    }
  }

  DenseMap<Value *, Value *> RawBases;
  IRBuilder<> PreB(P->getTerminator());
  for (AddrSpaceCastInst *ASC : Work) {
    auto *GEP = cast<GetElementPtrInst>(ASC->getPointerOperand());
    Value *Base = GEP->getPointerOperand();
    Value *&Raw = RawBases[Base];
    if (!Raw) {
      Raw = PreB.CreateAddrSpaceCast(Base, ASC->getDestTy(),
                                     Base->getName() + ".raw");
    }
    IRBuilder<> B(ASC);
    SmallVector<Value *, 4> Indices(GEP->indices());
    Value *Addr =
        GEP->isInBounds()
            ? B.CreateInBoundsGEP(GEP->getSourceElementType(), Raw, Indices)
            : B.CreateGEP(GEP->getSourceElementType(), Raw, Indices);
    Addr->takeName(ASC);
    ASC->replaceAllUsesWith(Addr);
    ASC->eraseFromParent();
    if (GEP->use_empty()) GEP->eraseFromParent();
  }
  return Work.size();
}

struct HelixLoopPollPass : public PassInfoMixin<HelixLoopPollPass> {
  // Returns whether the function changed; the analyses are invalidated then.
  static bool stripMinePolls(Function &F, FunctionAnalysisManager &FAM,
                             unsigned MaxStride) {
    SmallVector<PollLoop, 4> Work;
    auto Collect = [&]() {
      Work.clear();
      LoopInfo &LI = FAM.getResult<LoopAnalysis>(F);
      if (LI.empty()) return;
      ScalarEvolution &SE = FAM.getResult<ScalarEvolutionAnalysis>(F);
      for (Loop *L : LI.getLoopsInPreorder()) {
        PollLoop PL;
        if (collectPollLoop(*L, LI, SE, MaxStride, PL)) {
          Work.push_back(std::move(PL));
        }
      }
    };
    Collect();
    if (Work.empty()) return false;

    // The pipeline has rotated loops before this point, but it stops at a
    // header it would have to hoist a check out of first, which the poll
    // forbids. Bottom-tested loops are the ones the chunk test folds into.
    if (any_of(Work, [](const PollLoop &PL) {
          return PL.Stride != 0 && !PL.LatchExits;
        })) {
      FunctionPassManager Rotate;
      Rotate.addPass(createFunctionToLoopPassAdaptor(LoopRotatePass()));
      PreservedAnalyses PA = Rotate.run(F, FAM);
      FAM.invalidate(F, PA);
      Collect();
      if (Work.empty()) return true;
    }

    // Innermost loops are disjoint and each rewrite is local to its loop, so
    // none of them needs the analyses, which are stale from here on.
    for (PollLoop &PL : Work) stripMinePollLoop(F, PL);
    FAM.invalidate(F, PreservedAnalyses::none());
    return true;
  }

  static SmallVector<Loop *, 4> rangeCheckCandidates(LoopInfo &LI) {
    SmallVector<Loop *, 4> Work;
    for (Loop *L : LI.getLoopsInPreorder()) {
      if (L->isInnermost() && helix::RangeChecks::isCandidate(*L) &&
          isSafepointFreeLoop(*L)) {
        Work.push_back(L);
      }
    }
    return Work;
  }

  // Returns whether the function changed; the analyses are up to date then.
  static bool removeRangeChecks(Function &F, FunctionAnalysisManager &FAM) {
    if (!rangeChecksEnabled() ||
        rangeCheckCandidates(FAM.getResult<LoopAnalysis>(F)).empty()) {
      return false;
    }
    FunctionPassManager Forms;
    Forms.addPass(LoopSimplifyPass());
    Forms.addPass(LCSSAPass());
    PreservedAnalyses FormsPA = Forms.run(F, FAM);
    const bool FormsChanged = !FormsPA.areAllPreserved();
    FAM.invalidate(F, FormsPA);

    auto &LI = FAM.getResult<LoopAnalysis>(F);
    auto &DT = FAM.getResult<DominatorTreeAnalysis>(F);
    auto &SE = FAM.getResult<ScalarEvolutionAnalysis>(F);
    auto &TTI = FAM.getResult<TargetIRAnalysis>(F);
    helix::RangeChecks Checks(LI, DT, SE, TTI);
    for (Loop *L : rangeCheckCandidates(LI)) Checks.run(*L);
    if (Checks.ChecksRemoved == 0) return FormsChanged;
    gRangeChecksRemoved += Checks.ChecksRemoved;
    gRangeCheckCopies += Checks.LoopsCopied;
    FAM.invalidate(F, PreservedAnalyses::none());

    FunctionPassManager Merge;
    Merge.addPass(SimplifyCFGPass());
    FAM.invalidate(F, Merge.run(F, FAM));
    return true;
  }

  PreservedAnalyses run(Function &F, FunctionAnalysisManager &FAM) {
    if (F.isDeclaration() || !F.hasGC() || F.getGC() != "statepoint-example") {
      return PreservedAnalyses::all();
    }

    bool StripMined = false;
    unsigned MaxStride = loopPollMaxStride();
    const Function *Yield = F.getParent()->getFunction(kGCYieldName);
    if (MaxStride >= 2 && Yield && !Yield->use_empty()) {
      StripMined = stripMinePolls(F, FAM, MaxStride);
    }

    unsigned RawAddresses = 0;
    if (loopRawAddressesEnabled()) {
      LoopInfo &LI = FAM.getResult<LoopAnalysis>(F);
      for (Loop *L : LI.getLoopsInPreorder()) {
        RawAddresses += useRawBaseForLoopAddresses(*L);
      }
      gLoopRawAddresses += RawAddresses;
    }

    if (!StripMined) {
      if (RawAddresses != 0) FAM.invalidate(F, PreservedAnalyses::none());
      if (removeRangeChecks(F, FAM)) return PreservedAnalyses::none();
      if (RawAddresses == 0) return PreservedAnalyses::all();
      PreservedAnalyses PA;
      PA.preserveSet<CFGAnalyses>();
      return PA;
    }
    if (RawAddresses != 0) FAM.invalidate(F, PreservedAnalyses::none());

    // What the poll kept in the loop: invariant loads and the checks on them.
    FunctionPassManager Cleanup;
    LoopPassManager LPM;
    LPM.addPass(LICMPass(LICMOptions()));
    LPM.addPass(IndVarSimplifyPass());
    Cleanup.addPass(
        createFunctionToLoopPassAdaptor(std::move(LPM), /*UseMemorySSA=*/true));
    Cleanup.addPass(GVNPass());
    Cleanup.addPass(CorrelatedValuePropagationPass());
    Cleanup.addPass(InstCombinePass());
    Cleanup.addPass(SimplifyCFGPass());
    if (barrierLoopsEnabled()) {
      Cleanup.addPass(createFunctionToLoopPassAdaptor(
          helix::BarrierLoopPass(isSafepointFreeLoop, gBarrierLoops)));
      Cleanup.addPass(helix::BarrierChoicePass());
      Cleanup.addPass(SimplifyCFGPass());
    }
    FAM.invalidate(F, Cleanup.run(F, FAM));
    removeRangeChecks(F, FAM);
    return PreservedAnalyses::none();
  }
};

// Inline polls
// =============================================================================
//
// A poll is a call to `scalanative_GC_yield`, which reads one flag of the
// runtime and returns. As a call it is a safepoint: every GC value that lives
// across it is written to the stack before it and read back after it, on each
// entry of a method and each turn of a loop that kept its poll.
//
// When the backend names that flag on the declaration of the poll, as
//
//     declare void @scalanative_GC_yield() "helix-poll-flag"="<global>"
//                                          "helix-poll-flag-bits"="32"
//
// each poll that is left at the end of the pipeline becomes
//
//       %stop = load volatile i32, ptr @<global>
//       br (%stop != 0), poll.slow, poll.cont     ; almost never taken
//     poll.slow:
//       call void @scalanative_GC_yield()
//       br poll.cont
//
// The call, and with it the statepoint and its stack traffic, moves to a cold
// block; the usual path is a load, a test and a branch, on any target. The
// loop passes ran before this point and still saw polls as plain calls. Stack
// slots that follow a poll in the entry block move in front of it.
//
// The flag is a word that is not zero while the runtime wants something from
// the threads: to stop, or to hand over what they buffered for the collector.
// Its width defaults to one byte. The load is volatile so that it is done once at every poll and never hoisted.

static constexpr const char *kPollFlagAttr = "helix-poll-flag";
static constexpr const char *kPollFlagBitsAttr = "helix-poll-flag-bits";

static unsigned inlinePolls(Module &M) {
  Function *Yield = M.getFunction(kGCYieldName);
  if (!Yield || !Yield->isDeclaration()) return 0;
  Attribute FlagAttr = Yield->getFnAttribute(kPollFlagAttr);
  if (!FlagAttr.isStringAttribute()) return 0;
  StringRef FlagName = FlagAttr.getValueAsString();
  if (FlagName.empty()) return 0;

  unsigned Bits = 8;
  Attribute BitsAttr = Yield->getFnAttribute(kPollFlagBitsAttr);
  if (BitsAttr.isStringAttribute() &&
      (BitsAttr.getValueAsString().getAsInteger(10, Bits) ||
       (Bits != 8 && Bits != 32))) {
    return 0;
  }

  LLVMContext &Ctx = M.getContext();
  Type *FlagTy = Type::getIntNTy(Ctx, Bits);
  GlobalValue *Known = M.getNamedValue(FlagName);
  // Some other symbol of that name: leave the polls as they are.
  if (Known &&
      (!isa<GlobalVariable>(Known) || Known->getValueType() != FlagTy)) {
    return 0;
  }
  Constant *Flag = M.getOrInsertGlobal(FlagName, FlagTy);

  SmallVector<CallInst *, 64> Polls;
  for (User *U : Yield->users()) {
    auto *CI = dyn_cast<CallInst>(U);
    if (!CI || CI->getCalledFunction() != Yield || CI->isMustTailCall()) {
      continue;
    }
    const Function *F = CI->getFunction();
    if (!F->hasGC() || F->getGC() != "statepoint-example") continue;
    Polls.push_back(CI);
  }

  MDNode *Unlikely = MDBuilder(Ctx).createBranchWeights(1, 1 << 20);
  for (CallInst *CI : Polls) {
    BasicBlock *Head = CI->getParent();
    if (Head->isEntryBlock()) {
      // The stack slots of the frame stay in the entry block. Behind the
      // branch they would be allocated at run time and addressed through the
      // frame pointer, which costs a register and goes stale in a frame that
      // a continuation has copied to another stack.
      SmallVector<AllocaInst *, 8> Slots;
      for (auto It = std::next(CI->getIterator()), E = Head->end(); It != E;
           ++It) {
        auto *AI = dyn_cast<AllocaInst>(&*It);
        if (AI && AI->isStaticAlloca()) Slots.push_back(AI);
      }
      for (AllocaInst *AI : Slots) AI->moveBefore(CI);
    }
    BasicBlock *Cont =
        Head->splitBasicBlock(std::next(CI->getIterator()), "poll.cont");
    BasicBlock *Slow = Head->splitBasicBlock(CI->getIterator(), "poll.slow");
    Instruction *Jump = Head->getTerminator();
    IRBuilder<> B(Jump);
    LoadInst *Stop = B.CreateAlignedLoad(FlagTy, Flag, Align(Bits / 8),
                                         /*isVolatile=*/true, "poll.stop");
    Value *Pending = B.CreateICmpNE(Stop, ConstantInt::get(FlagTy, 0));
    B.CreateCondBr(Pending, Slow, Cont, Unlikely);
    Jump->eraseFromParent();
  }
  return Polls.size();
}

// Link-time optimization
// =============================================================================
//
// The statepoint pass runs in the link-time half of such a build. There the
// optimizer sees through the late compressed-reference helpers, which are
// opaque in a build without it.
//
// They are `linkonce_odr` in every module that calls them. ThinLTO keeps one
// copy and turns the others into imported (`available_externally`) bodies,
// which the pipeline drops before the statepoint pass could inline them. A
// full link makes the merged copy `internal`, and then infers attributes for
// it and may rewrite its signature or its calling convention, while the
// backend relies on it being opaque. This pass gives every copy the linkage
// back it was written with, before the first pass that looks at it: the body
// stays, nothing is inferred from it, and once all its calls are inlined it
// goes away.
//
// A function that ThinLTO imports may call a helper of a shape its new module
// never used. Such a helper has no body there and stays a call to the copy
// the link kept, which is the same code out of line.
//
// The C runtime is not part of the optimization: it finds the managed frame
// below it by the address it was called from, so none of its functions may be
// inlined into managed code. The poll therefore stays a declaration.

struct HelixLinkedHelpersPass : public PassInfoMixin<HelixLinkedHelpersPass> {
  PreservedAnalyses run(Module &M, ModuleAnalysisManager &) {
    bool Changed = false;
    for (Function &F : M) {
      if (!isLateHelper(&F) || F.isDeclaration() ||
          !(F.hasAvailableExternallyLinkage() || F.hasInternalLinkage())) {
        continue;
      }
      F.setLinkage(GlobalValue::LinkOnceODRLinkage);
      F.setVisibility(GlobalValue::HiddenVisibility);
      F.setDSOLocal(true);
      Changed = true;
    }
    return Changed ? PreservedAnalyses::none() : PreservedAnalyses::all();
  }
};

static bool lateStepEnabled(const char *Name) {
  const char *Env = std::getenv(Name);
  return !(Env && (std::strcmp(Env, "0") == 0 ||
                   std::strcmp(Env, "false") == 0));
}

// The helper bodies are inlined after the optimizer has run, so every decode
// and encode still reads the heap bounds from the runtime state record and
// repeats what its neighbours computed. Merging them is only sound once the
// statepoints are in place: before that a pointer has one name on both sides
// of a safepoint, and merging two encodes of it would carry a compressed
// reference across the safepoint. After the rewrite the two sides use
// different values, and a statepoint clobbers memory like any call. Functions
// that are left without statepoints are therefore skipped.
// `HELIX_SP_LATE_CSE=0` skips the step.
static unsigned cseAfterLateInlining(ArrayRef<Function *> Fns,
                                     FunctionAnalysisManager &FAM) {
  unsigned N = 0;
  for (Function *F : Fns) {
    if (!F->hasGC() || F->getGC() != "statepoint-example") continue;
    {
      helix::PinReaders Readers(*F);
      // Nothing above keeps the cached analyses of the function up to date.
      FAM.invalidate(*F, PreservedAnalyses::none());
      EarlyCSEPass(/*UseMemorySSA=*/false).run(*F, FAM);
    }
    FAM.invalidate(*F, PreservedAnalyses::none());
    if (std::getenv("HELIX_SP_VERIFY") && verifyFunction(*F, &errs())) {
      errs() << "[HelixSP VERIFY FAIL] after late CSE, fn=" << F->getName()
             << "\n";
    }
    N++;
  }
  return N;
}

// Shortens the paths from a compressed reference to its null test and to the
// next store of it, see HelixDecodeFold.h. This covers the decodes that were
// inlined from the start too, as in functions without a safepoint.
// `HELIX_SP_DECODE_FOLD=0` skips the step.
static void foldDecodes(Module &M, FunctionAnalysisManager &FAM,
                        helix::DecodeFoldStats &Folded) {
  for (Function &F : M) {
    if (F.isDeclaration() || !F.hasGC() ||
        F.getGC() != "statepoint-example") {
      continue;
    }
    helix::DecodeFoldStats S = helix::DecodeFold(F).run();
    if (!S.any()) continue;
    Folded += S;
    FAM.invalidate(F, PreservedAnalyses::none());
    if (std::getenv("HELIX_SP_VERIFY") && verifyFunction(F, &errs())) {
      errs() << "[HelixSP VERIFY FAIL] after decode folding, fn="
             << F.getName() << "\n";
    }
  }
}

// Of the whole process, like the counters of the poll pass.
static std::atomic<unsigned> gFreshLengthsFolded{0};
static std::atomic<unsigned> gFreshObjectsRemoved{0};
static std::atomic<unsigned> gFreshBarriersDropped{0};

// See HelixFreshObjects.h.
struct HelixFreshObjectsPass : public PassInfoMixin<HelixFreshObjectsPass> {
  PreservedAnalyses run(Function &F, FunctionAnalysisManager &) {
    if (!F.hasGC() || F.getGC() != "statepoint-example" ||
        !lateStepEnabled("HELIX_SP_FRESH_FOLD")) {
      return PreservedAnalyses::all();
    }
    helix::FreshObjects Fresh(F);
    if (!Fresh.run()) return PreservedAnalyses::all();
    gFreshLengthsFolded += Fresh.LengthsFolded;
    gFreshObjectsRemoved += Fresh.ObjectsRemoved;
    gFreshBarriersDropped += Fresh.BarriersDropped;
    PreservedAnalyses PA;
    if (!Fresh.CfgChanged) PA.preserveSet<CFGAnalyses>();
    return PA;
  }
};

// See HelixChunkLatch.h. `HELIX_SP_CHUNK_LATCH=0` skips the step.
static unsigned simplifyChunkLatches(Module &M) {
  unsigned N = 0;
  for (Function &F : M) {
    if (F.isDeclaration() || !F.hasGC() ||
        F.getGC() != "statepoint-example") {
      continue;
    }
    unsigned Changed = helix::ChunkLatches(F).run();
    N += Changed;
    if (Changed != 0 && std::getenv("HELIX_SP_VERIFY") &&
        verifyFunction(F, &errs())) {
      errs() << "[HelixSP VERIFY FAIL] after chunk latches, fn="
             << F.getName() << "\n";
    }
  }
  return N;
}

// `opt -passes=helix-chunk-latch`, for the regression tests.
struct HelixChunkLatchPass : public PassInfoMixin<HelixChunkLatchPass> {
  PreservedAnalyses run(Function &F, FunctionAnalysisManager &) {
    return helix::ChunkLatches(F).run() != 0 ? PreservedAnalyses::none()
                                             : PreservedAnalyses::all();
  }
};

struct HelixStatepointPass : public PassInfoMixin<HelixStatepointPass> {
  PreservedAnalyses run(Module &M, ModuleAnalysisManager &MAM) {
    HelixStatepointStats Stats;
    unsigned VarArgThunkCounter = 0;
    helix::NativeEntries Entries(M);
    if (lateStepEnabled("HELIX_SP_CHUNK_LATCH")) {
      Stats.ChunkLatches = simplifyChunkLatches(M);
    }
    for (Function &F : M) {
      promoteGCAllocas(F, Stats);
    }
    SmallVector<Function *, 32> LateInlined;
    helix::DecodeFoldStats Folded;
    lowerLateCompressedRefs(M, Entries, Stats, LateInlined);
    Stats.PollsInlined = inlinePolls(M);
    Stats.AllocsInlined = helix::AllocInliner(M).run();
    for (Function &F : M) {
      runOnFunction(F, M, Stats, VarArgThunkCounter);
    }
    auto &FAM =
        MAM.getResult<FunctionAnalysisManagerModuleProxy>(M).getManager();
    if (!LateInlined.empty() && lateStepEnabled("HELIX_SP_LATE_CSE")) {
      Stats.LateCseFunctions = cseAfterLateInlining(LateInlined, FAM);
    }
    if (lateStepEnabled("HELIX_SP_DECODE_FOLD")) foldDecodes(M, FAM, Folded);
    const bool EntriesChanged = Entries.run();
    // Last, since a branch that is rewritten loses the mark.
    unsigned NullChecksMarked = 0;
    for (Function &F : M) NullChecksMarked += helix::markImplicitNullChecks(F);
    if (NullChecksMarked) helix::locateFaultMaps(M);
    if (std::getenv("HELIX_SP_VERIFY")) {
      unsigned LeftBehind = 0, Refs = 0, Raws = 0, Compressed = 0, Bases = 0;
      unsigned Checked = 0, NoStatepoint = 0;
      for (Function &F : M) {
        if (F.isDeclaration()) continue;
        helix::RootCheck Check(F);
        LeftBehind += Check.run(errs());
        Refs += Check.Refs;
        Raws += Check.Raws;
        Compressed += Check.Compresseds;
        Bases += Check.Bases;
        Checked++;
        NoStatepoint += !Check.AnyStatepoint;
      }
      errs() << "[HelixSP ROOT CHECK] module=" << M.getModuleIdentifier()
             << " refs=" << Refs << " raw=" << Raws << " i32=" << Compressed
             << " bases=" << Bases << " functions=" << Checked
             << " without_statepoint=" << NoStatepoint
             << " left_behind=" << LeftBehind << "\n";
    }
    helix::SlotStats Slots;
    const bool SlotRoots = helix::lowerToSlotRoots(M, FAM, Slots);
    if (SlotRoots && std::getenv("HELIX_SP_VERIFY")) {
      for (Function &F : M) {
        if (!F.isDeclaration() && verifyFunction(F, &errs())) {
          report_fatal_error("HelixSlotRoots: invalid function");
        }
      }
    }
    if (statsEnabled()) {
      errs() << "[HelixStatepointPlugin] module=" << M.getModuleIdentifier()
             << " processed=" << Stats.FunctionsProcessed
             << " skipped_no_gc=" << Stats.FunctionsSkippedNoGC
             << " skipped_shared_lp=" << Stats.FunctionsSkippedSharedLP
             << " split_shared_lp=" << Stats.SharedLPsSplit
             << " no_sp=" << Stats.FunctionsNoSafepoints
             << " leaf_skipped=" << Stats.LeafCallsSkipped
             << " vararg_thunks=" << Stats.VarargThunksEmitted
             << " callee_as_fixed=" << Stats.CalleeAddrSpaceFixed
             << " statepoints=" << Stats.StatepointsEmitted
             << " relocates=" << Stats.RelocatesEmitted
             << " unwind_relocs=" << Stats.UnwindRelocsEmitted
             << " unwind_lp_used_skipped=" << Stats.UnwindLPSkippedUsed
             << " dead_relocs_pruned=" << Stats.DeadRelocsPruned
             << " non_dom_live=" << Stats.NonDomLiveFiltered
             << " non_dom_base=" << Stats.NonDomBaseFallback
             << " allocas_promoted=" << Stats.AllocasPromoted
             << " undefined_refs_cleared=" << Stats.UndefinedRefsCleared
             << " address_bits_recomputed=" << Stats.AddressBitsRecomputed
             << " address_bits_split=" << Stats.AddressBitsSplit
             << " address_bits_merged=" << Stats.AddressBitsMerged
             << " stack_slot_words=" << Stats.StackSlotWords
             << " raw_arg_pins=" << Stats.RawArgPins
             << " raw_arg_pins_skipped=" << Stats.RawArgPinsSkipped
             << " live_raw_pins=" << Stats.LiveRawPins
             << " late_decodes=" << Stats.LateDecodes
             << " late_encodes=" << Stats.LateEncodes
             << " late_decodes_repaired=" << Stats.LateDecodesRepaired
             << " late_encodes_repaired=" << Stats.LateEncodesRepaired
             << " late_round_trips_folded=" << Stats.LateRoundTripsFolded
             << " late_helpers_inlined=" << Stats.LateHelpersInlined
             << " late_helper_calls_left=" << Stats.LateHelperCallsLeft
             << " late_cse_fns=" << Stats.LateCseFunctions
             << " encodes_forwarded=" << Folded.Encodes
             << " null_tests_folded=" << Folded.Tests
             << " ref_phis_split=" << Folded.Phis
             << " decodes_sunk=" << Folded.Sunk
             << " bases_hoisted=" << Folded.Bases
             << " polls_inlined=" << Stats.PollsInlined
             << " allocs_inlined=" << Stats.AllocsInlined
             << " fresh_lengths_folded=" << gFreshLengthsFolded.load()
             << " fresh_objects_removed=" << gFreshObjectsRemoved.load()
             << " fresh_barriers_dropped=" << gFreshBarriersDropped.load()
             << " null_checks_marked=" << NullChecksMarked
             << " loop_polls_strip_mined=" << gLoopPollsStripMined.load()
             << " loop_polls_dropped=" << gLoopPollsDropped.load()
             << " loop_raw_addresses=" << gLoopRawAddresses.load()
             << " barrier_loops=" << gBarrierLoops.load()
             << " range_checks_removed=" << gRangeChecksRemoved.load()
             << " range_check_copies=" << gRangeCheckCopies.load()
             << " chunk_latches=" << Stats.ChunkLatches
             << " root_slots=" << Slots.Slots
             << " root_slot_calls=" << Slots.Calls
             << " root_slot_stores=" << Slots.Stores
             << " root_slot_early_stores=" << Slots.EarlyStores
             << " root_slot_loads=" << Slots.Loads
             << " root_slot_kept=" << Slots.Kept << "\n";
    }
    const bool FormatSelected = helix::selectStackMapFormat(M);
    return (Stats.StatepointsEmitted > 0 || Stats.AllocasPromoted > 0 ||
            Stats.UndefinedRefsCleared > 0 ||
            Stats.AddressBitsRecomputed > 0 || Stats.AddressBitsSplit > 0 ||
            Stats.LateHelpersInlined > 0 || Stats.PollsInlined > 0 ||
            Stats.AllocsInlined > 0 || Stats.LateDecodesRepaired > 0 ||
            Stats.LateEncodesRepaired > 0 || Stats.ChunkLatches > 0 ||
            Folded.any() || EntriesChanged || SlotRoots || FormatSelected)
               ? PreservedAnalyses::none()
               : PreservedAnalyses::all();
  }
};

} // namespace

// Slots in a frame are recorded relative to the stack pointer, so it must not
// move around a call. The x86 backend moves it to pass stack arguments with
// `push`, unless told not to: a build that misses the flag for that would run,
// and then lose track of an object at some collection. The option is global,
// like the flag. Not there without the x86 backend.
static void keepStackPointerFixed() {
  auto &Options = cl::getRegisteredOptions();
  auto It = Options.find("no-x86-call-frame-opt");
  if (It != Options.end())
    static_cast<cl::opt<bool> *>(It->second)->setValue(true);
}

extern "C" LLVM_ATTRIBUTE_WEAK PassPluginLibraryInfo
llvmGetPassPluginInfo() {
  return {LLVM_PLUGIN_API_VERSION, "HelixStatepointPlugin", LLVM_VERSION_STRING,
          [](PassBuilder &PB) {
            keepStackPointerFixed();
            helix::atModuleStart(PB,
                                 [](ModulePassManager &MPM, OptimizationLevel) {
                                   MPM.addPass(HelixLinkedHelpersPass());
                                 });
            // The full LTO pipeline has no hook between its inliner and its
            // vectorizer, so the loops are strip-mined before either. Its
            // input has lost the loop shape that the poll pass works on.
            PB.registerFullLinkTimeOptimizationEarlyEPCallback(
                [](ModulePassManager &MPM, OptimizationLevel Level) {
                  MPM.addPass(HelixLinkedHelpersPass());
                  if (Level == OptimizationLevel::O0) return;
                  FunctionPassManager FPM;
                  FPM.addPass(LoopSimplifyPass());
                  FPM.addPass(LCSSAPass());
                  FPM.addPass(HelixLoopPollPass());
                  MPM.addPass(
                      createModuleToFunctionPassAdaptor(std::move(FPM)));
                });
            PB.registerScalarOptimizerLateEPCallback(
                [](FunctionPassManager &FPM, OptimizationLevel) {
                  FPM.addPass(HelixLoopPollPass());
                });
            PB.registerPeepholeEPCallback(
                [](FunctionPassManager &FPM, OptimizationLevel) {
                  FPM.addPass(HelixFreshObjectsPass());
                });
            // `opt -passes=helix-loop-poll` and others, for the tests.
            PB.registerPipelineParsingCallback(
                [](StringRef Name, FunctionPassManager &FPM,
                   ArrayRef<PassBuilder::PipelineElement>) {
                  if (Name == "helix-fresh-objects") {
                    FPM.addPass(HelixFreshObjectsPass());
                    return true;
                  }
                  if (Name == "helix-chunk-latch") {
                    FPM.addPass(HelixChunkLatchPass());
                    return true;
                  }
                  if (Name != "helix-loop-poll") return false;
                  FPM.addPass(HelixLoopPollPass());
                  return true;
                });
            // After the pipeline of a compile, a ThinLTO backend or a full
            // LTO link, whichever one this plugin is loaded into.
            helix::atModuleEnd(
                PB, [](ModulePassManager &MPM, OptimizationLevel) {
                  MPM.addPass(HelixStatepointPass());
                });
          }};
}

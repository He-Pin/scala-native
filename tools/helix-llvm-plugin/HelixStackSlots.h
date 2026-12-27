// SPDX-License-Identifier: Apache-2.0
//
// Copyright 2026 Scala Native Contributors
//
// References in raw stack slots.
//
// `stackalloc[Ptr]` and friends give managed code memory in its own frame
// that no pass can turn into SSA values once its address has been handed out.
// The `expected` operand of a compare-and-swap is one: the runtime writes the
// reference it found into the slot, and the retry loop reads it back behind a
// safepoint poll. The slot is a plain address to LLVM, so the stack map has
// to be told about it, or the collector moves the object and the loop goes on
// with the address from before.
//
// `RawStackSlots` finds the words of such slots that can hold a reference and
// the safepoints at which it can still be read. The statepoint plugin lists
// them in the `deopt` operands of the statepoint, three for each run of words:
// the slot, the offset of the first word and the number of words. LLVM records
// the slot as a `Direct` location, which takes no instruction. A word may as
// well hold an address outside the heap or a number, so the runtime keeps the
// object in place and leaves the slot as it is.
//
// LLVM moves references as numbers and changes the type of a slot at will, so
// types say nothing. A word counts if the function stores something of a word
// or more in it, other than a constant, an address in the frame or a floating
// point number. All words of a slot count if its address reaches a call or if
// bytes are copied into it. References are never assembled from smaller parts.

#ifndef SCALANATIVE_HELIX_STACK_SLOTS_H
#define SCALANATIVE_HELIX_STACK_SLOTS_H

#include "HelixLlvmCompat.h"

#include "llvm/ADT/DenseMap.h"
#include "llvm/ADT/DenseSet.h"
#include "llvm/ADT/STLExtras.h"
#include "llvm/ADT/SmallPtrSet.h"
#include "llvm/ADT/SmallVector.h"
#include "llvm/IR/CFG.h"
#include "llvm/IR/Constants.h"
#include "llvm/IR/DataLayout.h"
#include "llvm/IR/DerivedTypes.h"
#include "llvm/IR/Function.h"
#include "llvm/IR/InstIterator.h"
#include "llvm/IR/Instructions.h"
#include "llvm/IR/IntrinsicInst.h"

#include <cstdint>
#include <utility>

namespace helix {

class RawStackSlots {
public:
  // `Count` words of `Slot`, the first one at byte `Offset`.
  struct Words {
    llvm::AllocaInst *Slot;
    uint64_t Offset;
    uint64_t Count;
  };

  explicit RawStackSlots(llvm::Function &F)
      : DL(F.getParent()->getDataLayout()) {
    llvm::SmallVector<llvm::AllocaInst *, 8> Allocas;
    llvm::SmallVector<llvm::CallBase *, 2> Registrations;
    for (llvm::Instruction &I : llvm::instructions(F)) {
      if (auto *AI = llvm::dyn_cast<llvm::AllocaInst>(&I)) {
        // A frame with slots of a size known only at run time has no size in
        // the stack map either and is scanned word by word.
        if (AI->isStaticAlloca() && AI->getType()->getAddressSpace() == 0 &&
            AI->getAlign().value() >= kWordBytes &&
            allocatedBytes(*AI) >= kWordBytes) {
          Allocas.push_back(AI);
        }
      } else if (auto *CB = llvm::dyn_cast<llvm::CallBase>(&I)) {
        const llvm::Function *Callee = CB->getCalledFunction();
        if (Callee && Callee->getName() == "scalanative_helix_push_stack_roots")
          Registrations.push_back(CB);
      }
    }
    if (Allocas.empty())
      return;
    for (llvm::CallBase *CB : Registrations)
      noteRegistered(*CB);
    for (llvm::AllocaInst *AI : Allocas)
      analyze(*AI);
  }

  bool empty() const { return Slots.empty(); }

  // The words that may hold a reference while `SP` runs and may be read
  // during the call or after it.
  llvm::SmallVector<Words, 4> wordsAt(const llvm::CallBase &SP) const {
    llvm::SmallVector<Words, 4> Live;
    for (const Slot &S : Slots)
      if (isLive(S, SP))
        Live.append(S.Runs.begin(), S.Runs.end());
    return Live;
  }

private:
  static constexpr uint64_t kWordBytes = 8;

  struct Slot {
    llvm::SmallVector<Words, 2> Runs;
    // The address was handed out for good: whatever runs later can read it.
    bool Captured = false;
    // Calls that get the address read or write the slot while they run.
    llvm::SmallPtrSet<const llvm::Instruction *, 8> Calls;
    // The first instruction of a block that may write a reference, and the
    // last one that may read one.
    llvm::DenseMap<const llvm::BasicBlock *, const llvm::Instruction *> Writes;
    llvm::DenseMap<const llvm::BasicBlock *, const llvm::Instruction *> Reads;
    // Blocks that start behind a write, and blocks that end ahead of a read.
    llvm::SmallPtrSet<const llvm::BasicBlock *, 16> Written;
    llvm::SmallPtrSet<const llvm::BasicBlock *, 16> ReadLater;
  };

  uint64_t allocatedBytes(const llvm::AllocaInst &AI) const {
    auto *Count = llvm::dyn_cast<llvm::ConstantInt>(AI.getArraySize());
    if (!Count || Count->getValue().getActiveBits() > 32)
      return 0;
    return DL.getTypeAllocSize(AI.getAllocatedType()).getKnownMinValue() *
           Count->getZExtValue();
  }

  // The slot and offset that `Ptr` addresses, or no slot.
  std::pair<llvm::AllocaInst *, uint64_t> wordOf(llvm::Value *Ptr) const {
    llvm::APInt Offset(DL.getIndexTypeSizeInBits(Ptr->getType()), 0);
    auto *AI = llvm::dyn_cast<llvm::AllocaInst>(
        Ptr->stripAndAccumulateConstantOffsets(DL, Offset,
                                               /*AllowNonInbounds=*/true));
    if (!AI || Offset.isNegative())
      return {nullptr, 0};
    return {AI, Offset.getZExtValue()};
  }

  // The runtime knows the references of a lambda on the stack by address and
  // updates them when it moves an object: `slots[i]` points to the field.
  void noteRegistered(llvm::CallBase &CB) {
    if (CB.arg_size() < 2)
      return;
    auto *List = llvm::dyn_cast<llvm::AllocaInst>(
        CB.getArgOperand(1)->stripPointerCasts());
    if (!List)
      return;
    llvm::SmallVector<llvm::Value *, 8> Work{List};
    llvm::SmallPtrSet<llvm::Value *, 8> Seen;
    while (!Work.empty()) {
      llvm::Value *V = Work.pop_back_val();
      if (!Seen.insert(V).second)
        continue;
      for (llvm::User *U : V->users()) {
        if (llvm::isa<llvm::GetElementPtrInst, llvm::BitCastInst>(U)) {
          Work.push_back(U);
        } else if (auto *SI = llvm::dyn_cast<llvm::StoreInst>(U)) {
          if (SI->getPointerOperand() != V ||
              !SI->getValueOperand()->getType()->isPointerTy())
            continue;
          auto [AI, Offset] = wordOf(SI->getValueOperand());
          if (AI)
            Registered.insert({AI, Offset});
        }
      }
    }
  }

  // Whether `V` can't be or contain a reference.
  static bool isNoReference(const llvm::Value *V) {
    if (llvm::isa<llvm::Constant>(V) ||
        V->getType()->getScalarType()->isFloatingPointTy())
      return true;
    return V->getType()->isPointerTy() &&
           llvm::isa<llvm::AllocaInst>(V->stripInBoundsOffsets());
  }

  void analyze(llvm::AllocaInst &AI) {
    const uint64_t NumWords = allocatedBytes(AI) / kWordBytes;
    Slot S;
    bool AllWords = false;
    llvm::SmallDenseSet<uint64_t, 8> Stored;
    llvm::SmallVector<const llvm::Instruction *, 8> Writes, Reads;

    auto noteStored = [&](llvm::Value *Ptr, const llvm::Value *Value,
                          const llvm::Instruction *At) {
      const uint64_t Size =
          DL.getTypeStoreSize(Value->getType()).getKnownMinValue();
      if (Size < kWordBytes || isNoReference(Value))
        return;
      Writes.push_back(At);
      auto [Base, Offset] = wordOf(Ptr);
      if (Base != &AI || Size > kMaxRuns * kWordBytes) {
        AllWords = true;
        return;
      }
      for (uint64_t W = llvm::alignTo(Offset, kWordBytes);
           W + kWordBytes <= Offset + Size; W += kWordBytes)
        if (W / kWordBytes < NumWords)
          Stored.insert(W / kWordBytes);
    };

    llvm::SmallVector<llvm::Value *, 16> Work{&AI};
    llvm::SmallPtrSet<llvm::Value *, 16> Seen;
    while (!Work.empty()) {
      llvm::Value *V = Work.pop_back_val();
      if (!Seen.insert(V).second)
        continue;
      for (llvm::Use &U : V->uses()) {
        auto *I = llvm::dyn_cast<llvm::Instruction>(U.getUser());
        if (!I)
          continue;
        if (llvm::isa<llvm::GetElementPtrInst, llvm::BitCastInst,
                      llvm::AddrSpaceCastInst, llvm::PHINode, llvm::SelectInst,
                      llvm::FreezeInst>(I)) {
          Work.push_back(I);
          continue;
        }
        if (llvm::isa<llvm::LoadInst>(I)) {
          Reads.push_back(I);
          continue;
        }
        if (llvm::isa<llvm::ICmpInst>(I))
          continue;
        if (auto *SI = llvm::dyn_cast<llvm::StoreInst>(I);
            SI && U.getOperandNo() == SI->getPointerOperandIndex()) {
          noteStored(SI->getPointerOperand(), SI->getValueOperand(), SI);
          continue;
        }
        if (auto *CX = llvm::dyn_cast<llvm::AtomicCmpXchgInst>(I);
            CX && U.getOperandNo() == CX->getPointerOperandIndex()) {
          Reads.push_back(CX);
          noteStored(CX->getPointerOperand(), CX->getNewValOperand(), CX);
          continue;
        }
        if (auto *RMW = llvm::dyn_cast<llvm::AtomicRMWInst>(I);
            RMW && U.getOperandNo() == RMW->getPointerOperandIndex()) {
          Reads.push_back(RMW);
          noteStored(RMW->getPointerOperand(), RMW->getValOperand(), RMW);
          continue;
        }
        if (auto *II = llvm::dyn_cast<llvm::IntrinsicInst>(I)) {
          if (II->isLifetimeStartOrEnd() || II->isDroppable())
            continue;
          // Repeats one byte, which no reference does.
          if (llvm::isa<llvm::MemSetInst>(II))
            continue;
          if (auto *MT = llvm::dyn_cast<llvm::MemTransferInst>(II)) {
            if (U.getOperandNo() != 0) {
              Reads.push_back(MT);
            } else if (!llvm::isa<llvm::Constant>(MT->getRawSource())) {
              Writes.push_back(MT);
              AllWords = true;
            }
            continue;
          }
        }
        // The address itself goes somewhere: into a call, into memory, into a
        // number or back to the caller.
        AllWords = true;
        Writes.push_back(I);
        Reads.push_back(I);
        auto *CB = llvm::dyn_cast<llvm::CallBase>(I);
        if (CB)
          S.Calls.insert(CB);
        if (!CB || !CB->isArgOperand(&U) ||
            !CB->doesNotCapture(CB->getArgOperandNo(&U)))
          S.Captured = true;
      }
    }
    if (!AllWords && Stored.empty())
      return;

    // Without the words that the runtime updates itself.
    auto addRun = [&](uint64_t First, uint64_t End) {
      if (First != End)
        S.Runs.push_back({&AI, First * kWordBytes, End - First});
    };
    if (AllWords) {
      llvm::SmallVector<uint64_t, 8> Skipped;
      for (const auto &[Owner, Offset] : Registered)
        if (Owner == &AI && Offset % kWordBytes == 0 &&
            Offset / kWordBytes < NumWords)
          Skipped.push_back(Offset / kWordBytes);
      llvm::sort(Skipped);
      uint64_t First = 0;
      for (uint64_t W : Skipped) {
        addRun(First, W);
        First = W + 1;
      }
      addRun(First, NumWords);
    } else {
      llvm::SmallVector<uint64_t, 8> Kept;
      for (uint64_t W : Stored)
        if (!Registered.count({&AI, W * kWordBytes}))
          Kept.push_back(W);
      llvm::sort(Kept);
      for (size_t I = 0; I != Kept.size();) {
        size_t E = I + 1;
        while (E != Kept.size() && Kept[E] == Kept[E - 1] + 1)
          ++E;
        addRun(Kept[I], Kept[E - 1] + 1);
        I = E;
      }
    }
    if (S.Runs.empty())
      return;
    if (S.Runs.size() > kMaxRuns) {
      const Words &Last = S.Runs.back();
      S.Runs.front().Count =
          (Last.Offset - S.Runs.front().Offset) / kWordBytes + Last.Count;
      S.Runs.resize(1);
    }
    findRange(S, Writes, Reads);
    Slots.push_back(std::move(S));
  }

  static void findRange(Slot &S,
                        llvm::ArrayRef<const llvm::Instruction *> Writes,
                        llvm::ArrayRef<const llvm::Instruction *> Reads) {
    llvm::SmallVector<const llvm::BasicBlock *, 16> Work;
    for (const llvm::Instruction *I : Writes) {
      const llvm::Instruction *&First = S.Writes[I->getParent()];
      if (!First || I->comesBefore(First))
        First = I;
      Work.push_back(I->getParent());
    }
    while (!Work.empty()) {
      for (const llvm::BasicBlock *Succ : llvm::successors(Work.pop_back_val()))
        if (S.Written.insert(Succ).second)
          Work.push_back(Succ);
    }
    if (S.Captured)
      return;
    for (const llvm::Instruction *I : Reads) {
      const llvm::Instruction *&Last = S.Reads[I->getParent()];
      if (!Last || Last->comesBefore(I))
        Last = I;
      Work.push_back(I->getParent());
    }
    while (!Work.empty()) {
      for (const llvm::BasicBlock *Pred :
           llvm::predecessors(Work.pop_back_val()))
        if (S.ReadLater.insert(Pred).second)
          Work.push_back(Pred);
    }
  }

  static bool isLive(const Slot &S, const llvm::CallBase &SP) {
    if (S.Calls.count(&SP))
      return true;
    const llvm::BasicBlock *BB = SP.getParent();
    if (!S.Written.count(BB)) {
      const llvm::Instruction *First = S.Writes.lookup(BB);
      if (!First || !First->comesBefore(&SP))
        return false;
    }
    if (S.Captured || S.ReadLater.count(BB))
      return true;
    const llvm::Instruction *Last = S.Reads.lookup(BB);
    return Last && SP.comesBefore(Last);
  }

  // A slot with more runs than this is listed as one, with the words between.
  static constexpr size_t kMaxRuns = 16;

  const llvm::DataLayout &DL;
  llvm::DenseSet<std::pair<llvm::AllocaInst *, uint64_t>> Registered;
  llvm::SmallVector<Slot, 4> Slots;
};

} // namespace helix

#endif // SCALANATIVE_HELIX_STACK_SLOTS_H

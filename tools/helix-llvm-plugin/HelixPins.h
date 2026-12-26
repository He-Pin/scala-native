// SPDX-License-Identifier: Apache-2.0
//
// Copyright 2026 Scala Native Contributors
//
// Pins of raw pointers in the stack map, as seen by later passes.
//
// The statepoint plugin keeps an object in place during a call by naming it in
// the `gc-live` bundle and by relocating it at the call. Nothing reads the
// relocated value, but without the relocation LLVM leaves the object out of
// the stack map. To every other pass such a call is dead code, so it carries
// an attribute that says what it is for, and passes that delete dead code run
// inside a `PinReaders` scope.

#ifndef SCALANATIVE_HELIX_PINS_H
#define SCALANATIVE_HELIX_PINS_H

#include "HelixLlvmCompat.h"

#include "llvm/ADT/STLExtras.h"
#include "llvm/ADT/SmallVector.h"
#include "llvm/IR/Attributes.h"
#include "llvm/IR/Function.h"
#include "llvm/IR/IRBuilder.h"
#include "llvm/IR/InstIterator.h"
#include "llvm/IR/Instructions.h"
#include "llvm/IR/IntrinsicInst.h"
#include "llvm/IR/Module.h"
#include "llvm/IR/Statepoint.h"

namespace helix {

inline constexpr const char *kPinRelocAttr = "helix-pin-relocation";

inline void markPinRelocation(llvm::CallInst *Reloc) {
  Reloc->addFnAttr(llvm::Attribute::get(Reloc->getContext(), kPinRelocAttr));
}

inline bool isPinRelocation(const llvm::Instruction *I) {
  auto *Reloc = llvm::dyn_cast<llvm::GCRelocateInst>(I);
  return Reloc && Reloc->getAttributes().hasFnAttr(kPinRelocAttr);
}

// Gives the pins of a function a reader for as long as it lives.
class PinReaders {
public:
  explicit PinReaders(llvm::Function &F) {
    llvm::SmallVector<llvm::Instruction *, 8> Pins;
    for (llvm::Instruction &I : llvm::instructions(F)) {
      if (isPinRelocation(&I)) Pins.push_back(&I);
    }
    if (Pins.empty()) return;
    llvm::LLVMContext &Ctx = F.getContext();
    Reader = llvm::Function::Create(
        llvm::FunctionType::get(llvm::Type::getVoidTy(Ctx),
                                {Pins.front()->getType()}, false),
        llvm::GlobalValue::ExternalLinkage, "__helix_pin_reader",
        F.getParent());
    Reader->setDoesNotThrow();
    for (llvm::Instruction *Pin : Pins) {
      llvm::IRBuilder<> B(Pin->getNextNode());
      B.CreateCall(Reader, {Pin});
    }
  }

  PinReaders(const PinReaders &) = delete;
  PinReaders &operator=(const PinReaders &) = delete;

  // The passes in between may have deleted or copied the calls, so ask the
  // function for the ones that are there now.
  ~PinReaders() {
    if (!Reader) return;
    for (llvm::User *U : llvm::make_early_inc_range(Reader->users())) {
      llvm::cast<llvm::CallInst>(U)->eraseFromParent();
    }
    Reader->eraseFromParent();
  }

private:
  llvm::Function *Reader = nullptr;
};

} // namespace helix

#endif // SCALANATIVE_HELIX_PINS_H

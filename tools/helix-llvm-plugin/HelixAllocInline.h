// SPDX-License-Identifier: Apache-2.0
//
// Copyright 2026 Scala Native Contributors
//
// Puts the common case of a small allocation into the caller.
//
// Nearly every small object comes out of the buffer its thread already owns:
// take the cursor, check the room, move the cursor, write the header. As a
// call, that is a statepoint, so everything that is live has to be on the
// stack before it and is read back behind it although nothing moved. Inline,
// only the path that leaves the buffer is a safepoint, and on the other one
// the live values stay in their registers.
//
//   head:   t = current thread; cur = t.cursor
//           if (t != null && t.limit - cur >= size) fast else slow
//   fast:   t.cursor = cur + size; header of cur = class; -> cont
//   slow:   r = call scalanative_GC_alloc_small(class, size); -> cont
//   cont:   object = phi [cur, fast], [r, slow]
//
// The step runs right before the statepoints are inserted. The fast path has
// no safepoint, so between the read of the thread and the store of the header
// neither can the collector run nor can a continuation move the frame to
// another thread. The slow path is the original call: it looks at the buffer
// again, so the two never have to agree on more than the layout below.
//
// The code generator asks for it with attributes on the declaration of
// `scalanative_GC_alloc_small`. It happens on 64-bit x86 and ARM Linux, where
// the thread is at a constant offset from the thread register. Everywhere else
// the call stays, and so it does in functions that are optimized for size.

#ifndef SCALANATIVE_HELIX_ALLOC_INLINE_H
#define SCALANATIVE_HELIX_ALLOC_INLINE_H

#include "HelixLlvmCompat.h"

#include "llvm/ADT/SmallVector.h"
#include "llvm/ADT/StringRef.h"
#include "llvm/IR/Constants.h"
#include "llvm/IR/IRBuilder.h"
#include "llvm/IR/InlineAsm.h"
#include "llvm/IR/Instructions.h"
#include "llvm/IR/MDBuilder.h"
#include "llvm/IR/Module.h"
#if __has_include("llvm/TargetParser/Triple.h")
#include "llvm/TargetParser/Triple.h"
#else
#include "llvm/ADT/Triple.h"
#endif

namespace helix {

class AllocInliner {
public:
  static constexpr const char *kAllocName = "scalanative_GC_alloc_small";
  // The variable that holds the current thread of the runtime.
  static constexpr const char *kThreadAttr = "helix-alloc-thread";
  // `tls` if every thread has its own, `global` in a single-threaded build.
  static constexpr const char *kThreadKindAttr = "helix-alloc-thread-kind";
  // The symbol that the class word of an object header is relative to.
  static constexpr const char *kClassBaseAttr = "helix-alloc-class-base";

  explicit AllocInliner(llvm::Module &M) : M(M), Ctx(M.getContext()) {}

  unsigned run() {
    llvm::Function *Alloc = M.getFunction(kAllocName);
    if (!Alloc || !Alloc->isDeclaration() || !findRuntime(*Alloc)) return 0;

    llvm::SmallVector<llvm::CallBase *, 64> Calls;
    for (llvm::User *U : Alloc->users()) {
      auto *CB = llvm::dyn_cast<llvm::CallBase>(U);
      // The call returns a reference and the declaration a raw pointer, so
      // LLVM does not call this a direct call of the function.
      if (CB && CB->getCalledOperand() == Alloc && shouldInline(*CB)) {
        Calls.push_back(CB);
      }
    }
    for (llvm::CallBase *CB : Calls)
      inlineCall(CB);
    return Calls.size();
  }

private:
  // The layout of HelixMutatorThread and HelixAllocBuffer, asserted there.
  static constexpr uint64_t kCursorOffset = 0;
  static constexpr uint64_t kLimitOffset = 8;
  // The layout of a compact object header.
  static constexpr uint64_t kClassOffset = 4;
  static constexpr uint64_t kObjectAlignment = 8;
  // Above this an object may not go to the buffer of the thread.
  static constexpr uint64_t kMaxSize = 8192;
  // As far ahead of the cursor as the runtime prefetches.
  static constexpr uint64_t kPrefetchDistance = 288;

  llvm::Module &M;
  llvm::LLVMContext &Ctx;
  llvm::GlobalValue *Thread = nullptr;
  llvm::GlobalValue *ClassBase = nullptr;
  bool IsTls = false;
  // Loads the thread-local at a constant offset from the thread register.
  const char *ReadThread = nullptr;
  const char *ReadThreadConstraints = nullptr;

  bool findRuntime(const llvm::Function &Alloc) {
    llvm::Attribute ThreadName = Alloc.getFnAttribute(kThreadAttr);
    llvm::Attribute Kind = Alloc.getFnAttribute(kThreadKindAttr);
    llvm::Attribute Base = Alloc.getFnAttribute(kClassBaseAttr);
    if (!ThreadName.isStringAttribute() || !Kind.isStringAttribute() ||
        !Base.isStringAttribute()) {
      return false;
    }
    llvm::Triple T(M.getTargetTriple());
    if (T.getArch() == llvm::Triple::x86_64) {
      ReadThread = "movq %fs:${1:c}@tpoff, $0";
      ReadThreadConstraints = "=r,i";
    } else if (T.getArch() == llvm::Triple::aarch64) {
      ReadThread = "mrs $0, tpidr_el0\n"
                   "add $0, $0, :tprel_hi12:$1\n"
                   "ldr $0, [$0, :tprel_lo12_nc:$1]";
      ReadThreadConstraints = "=r,S";
    } else {
      return false;
    }
    if (!T.isOSLinux() || T.isAndroid() ||
        M.getDataLayout().getPointerSizeInBits(0) != 64) {
      return false;
    }
    IsTls = Kind.getValueAsString() == "tls";
    if (!IsTls && Kind.getValueAsString() != "global") return false;
    ClassBase = M.getNamedValue(Base.getValueAsString());
    if (!ClassBase) {
      auto *GV = new llvm::GlobalVariable(
          M, llvm::Type::getInt8Ty(Ctx), /*isConstant=*/false,
          llvm::GlobalValue::ExternalLinkage, nullptr, Base.getValueAsString());
      GV->setDSOLocal(true);
      ClassBase = GV;
    }
    Thread = M.getNamedValue(ThreadName.getValueAsString());
    if (!Thread) {
      auto *GV = new llvm::GlobalVariable(
          M, llvm::PointerType::get(Ctx, 0), /*isConstant=*/false,
          llvm::GlobalValue::ExternalLinkage, nullptr,
          ThreadName.getValueAsString(), nullptr,
          IsTls ? llvm::GlobalValue::LocalExecTLSModel
                : llvm::GlobalValue::NotThreadLocal);
      GV->setDSOLocal(true);
      Thread = GV;
    }
    return Thread->isThreadLocal() == IsTls;
  }

  static bool shouldInline(const llvm::CallBase &CB) {
    const llvm::Function *F = CB.getFunction();
    if (!F->hasGC() || F->getGC() != "statepoint-example" ||
        F->hasFnAttribute(llvm::Attribute::Cold) || F->hasOptSize() ||
        F->hasFnAttribute(llvm::Attribute::OptimizeNone)) {
      return false;
    }
    if (const auto *CI = llvm::dyn_cast<llvm::CallInst>(&CB)) {
      // On the way to a throw, as for the exception itself.
      if (CI->isMustTailCall() ||
          llvm::isa<llvm::UnreachableInst>(CI->getParent()->getTerminator())) {
        return false;
      }
    } else if (!llvm::isa<llvm::InvokeInst>(&CB)) {
      return false;
    }
    if (CB.arg_size() != 2 || !CB.getType()->isPointerTy()) return false;
    const auto *Size = llvm::dyn_cast<llvm::ConstantInt>(CB.getArgOperand(1));
    return Size && !Size->isZero() && Size->getValue().ule(kMaxSize);
  }

  // The thread is read in one step that nothing can take apart, repeat, or
  // carry over a call: behind a safepoint a frame may go on in another
  // thread, and an address of a thread-local that LLVM kept from before would
  // still be the one of the first thread.
  llvm::Value *currentThread(llvm::IRBuilder<> &B) {
    llvm::Type *Ptr = llvm::PointerType::get(Ctx, 0);
    if (!IsTls) return B.CreateAlignedLoad(Ptr, Thread, llvm::Align(8), "self");
    auto *Ty = llvm::FunctionType::get(Ptr, {Ptr}, false);
    auto *Asm = llvm::InlineAsm::get(Ty, ReadThread, ReadThreadConstraints,
                                     /*hasSideEffects=*/true);
    llvm::CallInst *Self = B.CreateCall(Ty, Asm, {Thread}, "self");
    Self->setDoesNotThrow();
    Self->addFnAttr(llvm::Attribute::get(Ctx, "gc-leaf-function"));
    return Self;
  }

  // The offset of the class from the base, a constant where the module defines
  // the class as a part of the block that starts there.
  llvm::Value *classReference(llvm::IRBuilder<> &B, llvm::Value *Class) {
    const llvm::DataLayout &DL = M.getDataLayout();
    llvm::Type *I32 = llvm::Type::getInt32Ty(Ctx);
    llvm::Type *I64 = llvm::Type::getInt64Ty(Ctx);
    llvm::APInt Offset(DL.getIndexTypeSizeInBits(Class->getType()), 0);
    if (Class->stripAndAccumulateConstantOffsets(
            DL, Offset, /*AllowNonInbounds=*/true) == ClassBase) {
      return llvm::ConstantInt::get(I32, Offset.trunc(32));
    }
    return B.CreateTrunc(B.CreateSub(B.CreatePtrToInt(Class, I64),
                                     B.CreatePtrToInt(ClassBase, I64)),
                         I32);
  }

  // The stack slots of the frame stay in the entry block, see inlinePolls.
  static void keepSlotsInEntry(llvm::Instruction *At) {
    llvm::BasicBlock *BB = At->getParent();
    if (!BB->isEntryBlock()) return;
    llvm::SmallVector<llvm::AllocaInst *, 8> Slots;
    for (auto It = std::next(At->getIterator()), E = BB->end(); It != E; ++It) {
      auto *AI = llvm::dyn_cast<llvm::AllocaInst>(&*It);
      if (AI && AI->isStaticAlloca()) Slots.push_back(AI);
    }
    for (llvm::AllocaInst *AI : Slots)
      AI->moveBefore(before(At));
  }

  void inlineCall(llvm::CallBase *CB) {
    using namespace llvm;
    keepSlotsInEntry(CB);
    Type *I8 = Type::getInt8Ty(Ctx);
    Type *I32 = Type::getInt32Ty(Ctx);
    Type *I64 = Type::getInt64Ty(Ctx);
    uint64_t Size = cast<ConstantInt>(CB->getArgOperand(1))->getZExtValue();
    Size = (Size + kObjectAlignment - 1) & ~(kObjectAlignment - 1);

    BasicBlock *Head = CB->getParent();
    BasicBlock *Cont;
    BasicBlock *Slow;
    if (auto *II = dyn_cast<InvokeInst>(CB)) {
      // The result only exists on the normal edge, so the paths meet there.
      BasicBlock *Dest = II->getNormalDest();
      Slow = Head->splitBasicBlock(II->getIterator(), "alloc.slow");
      Cont = BasicBlock::Create(Ctx, "alloc.cont", Head->getParent(), Dest);
      BranchInst::Create(Dest, Cont);
      II->setNormalDest(Cont);
      // Splitting renamed the edge from Head to Slow; it now starts at Cont.
      for (PHINode &PN : Dest->phis())
        PN.replaceIncomingBlockWith(Slow, Cont);
    } else {
      Cont = Head->splitBasicBlock(std::next(CB->getIterator()), "alloc.cont");
      Slow = Head->splitBasicBlock(CB->getIterator(), "alloc.slow");
    }
    BasicBlock *Fast =
        BasicBlock::Create(Ctx, "alloc.fast", Head->getParent(), Slow);
    BasicBlock *Room =
        BasicBlock::Create(Ctx, "alloc.room", Head->getParent(), Fast);
    // Out of the way of the path that nearly always runs.
    MDNode *Likely = MDBuilder(Ctx).createBranchWeights(1 << 20, 1);

    Instruction *Jump = Head->getTerminator();
    IRBuilder<> B(Jump);
    B.SetCurrentDebugLocation(CB->getDebugLoc());
    Value *Self = currentThread(B);
    B.CreateCondBr(B.CreateIsNotNull(Self), Room, Slow, Likely);
    Jump->eraseFromParent();

    B.SetInsertPoint(Room);
    B.SetCurrentDebugLocation(CB->getDebugLoc());
    Value *CursorAddr = B.CreateConstInBoundsGEP1_64(I8, Self, kCursorOffset);
    Value *LimitAddr = B.CreateConstInBoundsGEP1_64(I8, Self, kLimitOffset);
    Value *Cursor = B.CreateAlignedLoad(I64, CursorAddr, Align(8), "cursor");
    Value *Limit = B.CreateAlignedLoad(I64, LimitAddr, Align(8), "limit");
    Value *Fits = B.CreateICmpUGE(B.CreateSub(Limit, Cursor),
                                  ConstantInt::get(I64, Size));
    B.CreateCondBr(Fits, Fast, Slow, Likely);

    B.SetInsertPoint(Fast);
    B.SetCurrentDebugLocation(CB->getDebugLoc());
    // The collector reads the cursor of a running thread for its statistics.
    StoreInst *Bump = B.CreateAlignedStore(
        B.CreateAdd(Cursor, ConstantInt::get(I64, Size)), CursorAddr, Align(8));
    Bump->setAtomic(AtomicOrdering::Monotonic);
    Value *Object = B.CreateIntToPtr(Cursor, CB->getType(), "object");
    Value *Ahead = B.CreateIntToPtr(
        B.CreateAdd(Cursor, ConstantInt::get(I64, kPrefetchDistance)),
        PointerType::get(Ctx, 0));
    B.CreateCall(getIntrinsicDecl(&M, Intrinsic::prefetch, {Ahead->getType()}),
                 {Ahead, ConstantInt::get(I32, 0), ConstantInt::get(I32, 3),
                  ConstantInt::get(I32, 1)});
    Value *Class = classReference(B, CB->getArgOperand(0));
    B.CreateAlignedStore(ConstantInt::get(I32, 0), Object, Align(8));
    B.CreateAlignedStore(Class,
                         B.CreateConstInBoundsGEP1_64(I8, Object, kClassOffset),
                         Align(4));
    B.CreateBr(Cont);

    if (!CB->use_empty()) {
      PHINode *Result =
          PHINode::Create(CB->getType(), 2, "", before(&Cont->front()));
      CB->replaceAllUsesWith(Result);
      Result->addIncoming(Object, Fast);
      Result->addIncoming(CB, Slow);
      Result->takeName(CB);
    }
  }
};

} // namespace helix

#endif // SCALANATIVE_HELIX_ALLOC_INLINE_H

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
// An array works the same way. Its room depends on the length, which `head`
// also compares with the longest array that goes to the buffer, and its header
// holds the length and the element size as well.
//
// The code generator asks for it with attributes on the declarations of
// `scalanative_GC_alloc_small` and `scalanative_GC_alloc_array`. It happens on
// 64-bit x86 and ARM Linux, where the thread is at a constant offset from the
// thread register. Everywhere else the call stays, and so it does in functions
// that are optimized for size.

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
  static constexpr const char *kObjectName = "scalanative_GC_alloc_small";
  static constexpr const char *kArrayName = "scalanative_GC_alloc_array";
  // The variable that holds the current thread of the runtime.
  static constexpr const char *kThreadAttr = "helix-alloc-thread";
  // `tls` if every thread has its own, `global` in a single-threaded build.
  static constexpr const char *kThreadKindAttr = "helix-alloc-thread-kind";
  // The symbol that the class word of an object header is relative to.
  static constexpr const char *kClassBaseAttr = "helix-alloc-class-base";
  // The class of byte arrays that never go to the buffer of the thread.
  static constexpr const char *kPinnedClassAttr = "helix-alloc-pinned-class";
  // The classes of arrays without references, with a comma in between.
  static constexpr const char *kLeafClassesAttr = "helix-alloc-leaf-classes";
  // From this size on the runtime keeps such arrays apart from other objects.
  static constexpr const char *kLeafBytesAttr = "helix-alloc-leaf-bytes";
  // What the runtime rounds sizes up to, 8 if the declaration does not say.
  static constexpr const char *kAlignmentAttr = "helix-alloc-alignment";

  explicit AllocInliner(llvm::Module &M) : M(M), Ctx(M.getContext()) {}

  unsigned run() {
    return inlineCallsOf(kObjectName, /*Array=*/false) +
           inlineCallsOf(kArrayName, /*Array=*/true);
  }

private:
  // The layout of HelixMutatorThread and HelixAllocBuffer, asserted there.
  static constexpr uint64_t kCursorOffset = 0;
  static constexpr uint64_t kLimitOffset = 8;
  // The layout of a compact object header.
  static constexpr uint64_t kClassOffset = 4;
  static constexpr uint64_t kLengthOffset = 8;
  static constexpr uint64_t kStrideOffset = 12;
  static constexpr uint64_t kArrayHeaderSize = 16;
  // Above this an object may not go to the buffer of the thread.
  static constexpr uint64_t kMaxSize = 8192;
  // The same for the length of an array.
  static constexpr uint64_t kMaxLength = 8192;
  // As far ahead of the cursor as the runtime prefetches.
  static constexpr uint64_t kPrefetchDistance = 288;

  llvm::Module &M;
  llvm::LLVMContext &Ctx;
  llvm::GlobalValue *Thread = nullptr;
  llvm::GlobalValue *ClassBase = nullptr;
  // Null in a module that does not know the class.
  llvm::GlobalValue *PinnedClass = nullptr;
  // Those the module knows.
  llvm::SmallVector<llvm::GlobalValue *, 8> LeafClasses;
  uint64_t ObjectAlignment = 8;
  // Zero if the runtime does not keep their arrays apart.
  uint64_t LeafBytes = 0;
  bool IsTls = false;
  // Loads the thread-local at a constant offset from the thread register.
  const char *ReadThread = nullptr;
  const char *ReadThreadConstraints = nullptr;

  unsigned inlineCallsOf(const char *Name, bool Array) {
    llvm::Function *Alloc = M.getFunction(Name);
    if (!Alloc || !Alloc->isDeclaration() || !findRuntime(*Alloc, Array)) {
      return 0;
    }
    llvm::SmallVector<llvm::CallBase *, 64> Calls;
    for (llvm::User *U : Alloc->users()) {
      auto *CB = llvm::dyn_cast<llvm::CallBase>(U);
      // The call returns a reference and the declaration a raw pointer, so
      // LLVM does not call this a direct call of the function.
      if (CB && CB->getCalledOperand() == Alloc && inlinesInto(*CB) &&
          (Array ? isSmallArray(*CB) : isSmallObject(*CB))) {
        Calls.push_back(CB);
      }
    }
    for (llvm::CallBase *CB : Calls)
      inlineCall(CB, Array);
    return Calls.size();
  }

  bool findRuntime(const llvm::Function &Alloc, bool Array) {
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
    if (!findAlignment(Alloc)) return false;
    if (Array) {
      llvm::Attribute Pinned = Alloc.getFnAttribute(kPinnedClassAttr);
      if (!Pinned.isStringAttribute()) return false;
      PinnedClass = M.getNamedValue(Pinned.getValueAsString());
      if (!findLeafLimit(Alloc)) return false;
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

  bool findAlignment(const llvm::Function &Alloc) {
    llvm::Attribute Given = Alloc.getFnAttribute(kAlignmentAttr);
    ObjectAlignment = 8;
    return !Given.isStringAttribute() ||
           (!Given.getValueAsString().getAsInteger(10, ObjectAlignment) &&
            llvm::isPowerOf2_64(ObjectAlignment) && ObjectAlignment >= 8);
  }

  // Fails for a limit that leaves no room for an array.
  bool findLeafLimit(const llvm::Function &Alloc) {
    llvm::Attribute Bytes = Alloc.getFnAttribute(kLeafBytesAttr);
    if (!Bytes.isStringAttribute()) return true;
    llvm::Attribute Classes = Alloc.getFnAttribute(kLeafClassesAttr);
    if (!Classes.isStringAttribute() ||
        Bytes.getValueAsString().getAsInteger(10, LeafBytes) ||
        LeafBytes % ObjectAlignment != 0 ||
        LeafBytes < kArrayHeaderSize + 2 * ObjectAlignment) {
      return false;
    }
    llvm::SmallVector<llvm::StringRef, 8> Names;
    Classes.getValueAsString().split(Names, ',');
    for (llvm::StringRef Name : Names) {
      if (llvm::GlobalValue *Class = M.getNamedValue(Name))
        LeafClasses.push_back(Class);
    }
    return true;
  }

  static bool inlinesInto(const llvm::CallBase &CB) {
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
    return CB.getType()->isPointerTy();
  }

  static bool isSmallObject(const llvm::CallBase &CB) {
    if (CB.arg_size() != 2) return false;
    const auto *Size = llvm::dyn_cast<llvm::ConstantInt>(CB.getArgOperand(1));
    return Size && !Size->isZero() && Size->getValue().ule(kMaxSize);
  }

  // The length may be a variable, the element size is part of the code.
  bool isSmallArray(const llvm::CallBase &CB) const {
    if (CB.arg_size() != 3) return false;
    const auto *Stride = llvm::dyn_cast<llvm::ConstantInt>(CB.getArgOperand(2));
    if (!Stride || Stride->getValue().ugt(8) ||
        !Stride->getValue().isPowerOf2()) {
      return false;
    }
    const auto *Length = llvm::dyn_cast<llvm::ConstantInt>(CB.getArgOperand(1));
    if (Length && Length->getValue().ugt(maxLength(CB))) return false;
    return !Stride->isOne() || !mayBePinned(CB.getArgOperand(0));
  }

  // The longest array of this class that may go to the buffer of the thread.
  uint64_t maxLength(const llvm::CallBase &CB) const {
    if (!LeafBytes || !mayBeLeaf(CB.getArgOperand(0))) return kMaxLength;
    // One step of the alignment below the limit, as sizes are rounded up.
    uint64_t Stride =
        llvm::cast<llvm::ConstantInt>(CB.getArgOperand(2))->getZExtValue();
    return std::min(kMaxLength,
                    (LeafBytes - ObjectAlignment - kArrayHeaderSize) / Stride);
  }

  // Whether this may be a class of arrays without references.
  bool mayBeLeaf(const llvm::Value *Class) const {
    return !llvm::isa<llvm::Constant>(Class) ||
           llvm::any_of(LeafClasses, [&](const llvm::GlobalValue *Leaf) {
             return isClass(Class, Leaf);
           });
  }

  // Whether this may be the class of the arrays that the collector must not
  // move.
  bool mayBePinned(const llvm::Value *Class) const {
    return !llvm::isa<llvm::Constant>(Class) || isClass(Class, PinnedClass);
  }

  // Whether a constant is this class. A module that has no name for the class
  // cannot allocate its objects by a class that is a constant.
  bool isClass(const llvm::Value *Class, const llvm::GlobalValue *Known) const {
    if (!Known) return false;
    const llvm::DataLayout &DL = M.getDataLayout();
    auto Resolve = [&](const llvm::Value *V, llvm::APInt &Offset) {
      Offset = llvm::APInt(DL.getIndexTypeSizeInBits(V->getType()), 0);
      return V->stripAndAccumulateConstantOffsets(DL, Offset,
                                                  /*AllowNonInbounds=*/true);
    };
    llvm::APInt ClassOffset, KnownOffset;
    const llvm::Value *Of = Resolve(Class, ClassOffset);
    // An alias stands for the place it names.
    const llvm::Value *KnownOf = Resolve(Known, KnownOffset);
    return Of == KnownOf && ClassOffset == KnownOffset;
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

  // The bytes the object takes, a constant unless the length is a variable.
  llvm::Value *roomFor(llvm::IRBuilder<> &B, const llvm::CallBase &CB,
                       bool Array) const {
    llvm::Value *Bytes = CB.getArgOperand(1);
    if (Array) {
      llvm::Value *Stride = CB.getArgOperand(2);
      Bytes =
          B.CreateAdd(B.CreateMul(Bytes, Stride), B.getInt64(kArrayHeaderSize));
    }
    return B.CreateAnd(B.CreateAdd(Bytes, B.getInt64(ObjectAlignment - 1)),
                       B.getInt64(~(ObjectAlignment - 1)));
  }

  void inlineCall(llvm::CallBase *CB, bool Array) {
    using namespace llvm;
    keepSlotsInEntry(CB);
    Type *I8 = Type::getInt8Ty(Ctx);
    Type *I32 = Type::getInt32Ty(Ctx);
    Type *I64 = Type::getInt64Ty(Ctx);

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
    Value *Size = roomFor(B, *CB, Array);
    Value *Fits = B.CreateICmpUGE(B.CreateSub(Limit, Cursor), Size);
    if (Array) {
      // Also keeps the size of a longer array from wrapping around.
      Fits = B.CreateAnd(
          Fits,
          B.CreateICmpULE(CB->getArgOperand(1), B.getInt64(maxLength(*CB))));
    }
    B.CreateCondBr(Fits, Fast, Slow, Likely);

    B.SetInsertPoint(Fast);
    B.SetCurrentDebugLocation(CB->getDebugLoc());
    // The collector reads the cursor of a running thread for its statistics.
    StoreInst *Bump =
        B.CreateAlignedStore(B.CreateAdd(Cursor, Size), CursorAddr, Align(8));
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
    if (Array) {
      auto Field = [&](uint64_t Offset, uint64_t FieldAlignment, Value *V) {
        B.CreateAlignedStore(B.CreateTrunc(V, I32),
                             B.CreateConstInBoundsGEP1_64(I8, Object, Offset),
                             Align(FieldAlignment));
      };
      Field(kLengthOffset, 8, CB->getArgOperand(1));
      Field(kStrideOffset, 4, CB->getArgOperand(2));
    }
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

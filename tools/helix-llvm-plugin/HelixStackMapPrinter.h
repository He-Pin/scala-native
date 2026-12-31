// SPDX-License-Identifier: Apache-2.0
//
// Copyright 2026 Scala Native Contributors
//
// Stack maps in the format that HelixStackMap.c uses in place.
//
// The format of LLVM (https://llvm.org/docs/StackMaps.html) describes each call
// on its own, with 12 bytes for every location and one for each of the base and
// the derived pointer, even where both are the same. The runtime has to read
// all of it to find the record of a call. Few frames differ in what they
// hold though, and the linker can sort: this writes
//
//   helix_sm_index   for each function { first call - ., records - . }, in the
//                    order of the code, because the sections are linked to
//                    those of the functions (SHF_LINK_ORDER). The runtime
//                    sorts them itself after a linker that does not, as gold;
//   .helix_sm_data   for each function the number of its calls, the offsets of
//                    their return addresses, and for each call the distance
//                    from the start of the function's data to a frame;
//                    then every different frame of the module once.
//
// A frame is a HelixStackMapEntry and its HelixStackMapLocations. All of it is
// position independent, so the loader has nothing to do either.
//
// LLVM asks the metadata printer of the GC strategy for the stack maps. The
// functions of modules with the flag `helix-stack-maps` get a strategy of their
// own once they are finished; targets without ELF keep the format of LLVM, and
// for those of macOS this only keeps it from being dropped by the linker.

#ifndef SCALANATIVE_HELIX_STACK_MAP_PRINTER_H
#define SCALANATIVE_HELIX_STACK_MAP_PRINTER_H

#include "HelixLlvmCompat.h"

#include "llvm/ADT/DenseMap.h"
#include "llvm/ADT/STLExtras.h"
#include "llvm/ADT/StringMap.h"
#include "llvm/BinaryFormat/ELF.h"
#include "llvm/CodeGen/AsmPrinter.h"
#include "llvm/CodeGen/GCMetadata.h"
#include "llvm/CodeGen/GCMetadataPrinter.h"
#include "llvm/CodeGen/StackMaps.h"
#include "llvm/IR/DataLayout.h"
#include "llvm/IR/DerivedTypes.h"
#include "llvm/IR/Function.h"
#include "llvm/IR/GCStrategy.h"
#include "llvm/IR/Module.h"
#include "llvm/MC/MCContext.h"
#include "llvm/MC/MCExpr.h"
#include "llvm/MC/MCSectionELF.h"
#include "llvm/MC/MCStreamer.h"
#include "llvm/MC/MCSymbolELF.h"
#include "llvm/Support/ErrorHandling.h"
#include "llvm/Target/TargetMachine.h"
#if LLVM_VERSION_MAJOR >= 17
#include "llvm/TargetParser/Triple.h"
#else
#include "llvm/ADT/Triple.h"
#endif

#include <cstdint>
#include <optional>
#include <string>
#include <vector>

namespace helix {

constexpr const char *kStackMapStrategy = "helix-statepoint";
constexpr const char *kStackMapFlag = "helix-stack-maps";

// Like the strategy `statepoint-example`, except that it has a printer.
class StackMapStrategy : public llvm::GCStrategy {
public:
  StackMapStrategy() {
    UseStatepoints = true;
    UseRS4GC = true;
    NeededSafePoints = false;
    UsesMetadata = true;
  }

  std::optional<bool>
  isGCManagedPointer(const llvm::Type *Ty) const override {
    return llvm::cast<llvm::PointerType>(Ty)->getAddressSpace() == 1;
  }
};

// Collects the calls of a module and writes the table.
class StackMapWriter {
public:
  // The constants of HelixStackMap.h.
  static constexpr uint16_t kNoBase = 0xffff;
  static constexpr uint8_t kIndirect = llvm::StackMaps::Location::Indirect;

  // HelixStackMapLocation
  struct Root {
    int32_t Offset;
    uint16_t Base; // the index of the root that this one is derived from
    uint8_t Reg;
    uint8_t Type; // 0 if the frame has to be scanned word by word
    bool Derived;
  };
  static constexpr Root kUnlisted = {0, kNoBase, 0, 0, true};

private:
  static constexpr uint16_t kInPlace = 2; // HELIX_SM_ENTRY_IN_PLACE
  static constexpr uint16_t kUsesFp = 4;  // HELIX_SM_ENTRY_USES_FP

  struct Call {
    const llvm::MCSymbol *Return;
    const llvm::MCExpr *Offset; // from the start of the function
    uint32_t Frame;             // where its frame is among the frames
  };

  struct Function {
    const llvm::MCSectionELF *Code;
    llvm::MCSymbol *Data;
    std::vector<Call> Calls;
  };

  llvm::AsmPrinter &AP;
  std::vector<Function> Functions;
  llvm::StringMap<uint32_t> FramePlaces;
  std::string Frames;

  // The section of the index entries for functions in the section `Code`.
  static llvm::MCSection *indexSection(llvm::MCContext &Ctx,
                                       const llvm::MCSectionELF *Code) {
    unsigned Flags = llvm::ELF::SHF_ALLOC | llvm::ELF::SHF_LINK_ORDER;
    llvm::StringRef Group;
    if (const llvm::MCSymbolELF *G = Code->getGroup()) {
      Group = G->getName();
      Flags |= llvm::ELF::SHF_GROUP;
    }
    return Ctx.getELFSection(
        "helix_sm_index", llvm::ELF::SHT_PROGBITS, Flags, 0, Group,
        Code->isComdat(), Code->getUniqueID(),
        static_cast<const llvm::MCSymbolELF *>(Code->getBeginSymbol()));
  }

  // Whether this root can be in the frame, which has to be scanned word by word
  // otherwise. The runtime checks the same for the frame that it finds.
  bool isInFrame(const Root &R, uint64_t StackSize) const {
    if (R.Type == llvm::StackMaps::Location::Register) {
      // Only a walk over all callees could tell which of them saved it where.
      llvm::report_fatal_error("the stack map has a reference in a register");
    }
    if (R.Type != kIndirect) return false;
    if (R.Reg != stackPointer(AP.TM.getTargetTriple()) ||
        StackSize > UINT32_MAX) {
      return true;
    }
    return R.Offset >= 0 && R.Offset + AP.getPointerSize() <= StackSize;
  }

public:
  explicit StackMapWriter(llvm::AsmPrinter &AP) : AP(AP) {}

  static bool supports(const llvm::Triple &Target) {
    return Target.isOSBinFormatELF() && Target.isLittleEndian();
  }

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

  // The calls of a function follow in the order of their return addresses.
  void beginFunction(const llvm::MCSection &Code) {
    Functions.push_back({static_cast<const llvm::MCSectionELF *>(&Code),
                         AP.OutContext.createTempSymbol(),
                         {}});
  }

  void addCall(const llvm::MCSymbol *Return, const llvm::MCExpr *Offset,
               uint64_t StackSize, llvm::ArrayRef<Root> Roots) {
    if (!llvm::all_of(Roots, [&](const Root &R) {
          return isInFrame(R, StackSize);
        })) {
      Roots = kUnlisted;
    }
    uint16_t Flags = kInPlace;
    for (const Root &R : Roots) {
      // rbp has the number 6 in DWARF.
      if (AP.TM.getTargetTriple().getArch() == llvm::Triple::x86_64 &&
          R.Type == kIndirect && R.Reg == 6) {
        Flags |= kUsesFp;
      }
    }
    std::string Bytes;
    auto Put = [&Bytes](uint64_t Value, unsigned Size) {
      for (; Size > 0; Size--, Value >>= 8) {
        Bytes.push_back(static_cast<char>(Value & 0xff));
      }
    };
    // A frame of a size that changes while it runs has the size UINT64_MAX.
    Put(StackSize <= UINT32_MAX ? StackSize : 0, 4);
    Put(0, 4);
    Put(Roots.size(), 2);
    Put(Flags, 2);
    for (const Root &R : Roots) {
      Put(static_cast<uint32_t>(R.Offset), 4);
      Put(R.Base, 2);
      Put(R.Reg, 1);
      Put((R.Derived ? 1 : 0) | R.Type << 1, 1);
    }
    auto Place =
        FramePlaces.try_emplace(Bytes, static_cast<uint32_t>(Frames.size()));
    if (Place.second) Frames += Bytes;
    Functions.back().Calls.push_back({Return, Offset, Place.first->second});
  }

  void finish() {
    if (Functions.empty()) return;
    llvm::MCContext &Ctx = AP.OutContext;
    llvm::MCStreamer &OS = *AP.OutStreamer;
    size_t ToFrames = 0; // from the place that is written to
    for (const Function &F : Functions) ToFrames += 4 + 8 * F.Calls.size();
    OS.switchSection(Ctx.getELFSection(".helix_sm_data",
                                       llvm::ELF::SHT_PROGBITS,
                                       llvm::ELF::SHF_ALLOC));
    OS.emitValueToAlignment(llvm::Align(4));
    for (const Function &F : Functions) {
      OS.emitLabel(F.Data);
      OS.emitInt32(F.Calls.size());
      for (const Call &C : F.Calls) OS.emitValue(C.Offset, 4);
      for (const Call &C : F.Calls) OS.emitInt32(ToFrames + C.Frame);
      ToFrames -= 4 + 8 * F.Calls.size();
    }
    OS.emitBytes(Frames);

    for (const Function &F : Functions) {
      OS.switchSection(indexSection(Ctx, F.Code));
      OS.emitValueToAlignment(llvm::Align(4));
      for (const llvm::MCSymbol *To : {F.Calls.front().Return,
                                       static_cast<const llvm::MCSymbol *>(
                                           F.Data)}) {
        llvm::MCSymbol *Here = Ctx.createTempSymbol();
        OS.emitLabel(Here);
        OS.emitValue(llvm::MCBinaryExpr::createSub(
                         llvm::MCSymbolRefExpr::create(To, Ctx),
                         llvm::MCSymbolRefExpr::create(Here, Ctx), Ctx),
                     4);
      }
    }
  }
};

class StackMapPrinter : public llvm::GCMetadataPrinter {
  using Location = llvm::StackMaps::Location;
  using Root = StackMapWriter::Root;

  static constexpr uint16_t kNoBase = StackMapWriter::kNoBase;
  static constexpr int64_t kMaxRawWords = 4096;

  static bool isConstant(const Location &L) {
    return L.Type == Location::Constant || L.Type == Location::ConstantIndex;
  }

  static bool isSlotOffset(int64_t V) { return V == static_cast<int32_t>(V); }

  // The deopt operands of a statepoint list the raw stack slots of the frame,
  // see HelixStackSlots.h: the slot, the offset of the first word and the
  // number of words. Any of those words can hold a reference or anything else,
  // so each one is a derived pointer without a base. Returns false if the
  // operands say something else.
  static bool addRawSlots(llvm::ArrayRef<Location> Deopt,
                          std::vector<Root> &Roots) {
    for (; !Deopt.empty(); Deopt = Deopt.drop_front(3)) {
      if (Deopt.size() < 3) return false;
      const Location &Slot = Deopt[0], &First = Deopt[1], &Count = Deopt[2];
      if (isConstant(Slot)) continue; // the slot is gone
      if (Slot.Type != Location::Direct || Slot.Reg > 0xff ||
          !isSlotOffset(Slot.Offset) || First.Type != Location::Constant ||
          First.Offset < 0 || Count.Type != Location::Constant ||
          Count.Offset <= 0 || Count.Offset > kMaxRawWords ||
          static_cast<int64_t>(Roots.size()) + Count.Offset > kMaxRawWords ||
          !isSlotOffset(Slot.Offset + First.Offset + Count.Offset * 8)) {
        return false;
      }
      const int64_t Start = Slot.Offset + First.Offset;
      for (int64_t W = 0; W < Count.Offset; W++) {
        Roots.push_back({static_cast<int32_t>(Start + W * 8), kNoBase,
                         static_cast<uint8_t>(Slot.Reg), Location::Indirect,
                         true});
      }
    }
    return true;
  }

  // Pairs of a base and a derived pointer. Each place is listed once, and a
  // pointer that is its own base is no derived one.
  static bool addPairs(llvm::ArrayRef<Location> Pairs,
                       std::vector<Root> &Roots) {
    llvm::DenseMap<uint64_t, uint16_t> Seen;
    uint16_t Base = kNoBase;
    for (size_t I = 0; I < Pairs.size(); I++) {
      const Location &L = Pairs[I];
      const bool Derived = I & 1;
      if (!Derived) Base = kNoBase;
      if ((L.Type != Location::Indirect && L.Type != Location::Register) ||
          L.Size != 8) {
        continue;
      }
      const int64_t Offset = L.Type == Location::Register ? 0 : L.Offset;
      if (L.Reg > 0xff || !isSlotOffset(Offset) || Roots.size() >= kNoBase) {
        return false;
      }
      const uint64_t Key = static_cast<uint64_t>(L.Reg) << 40 |
                           static_cast<uint64_t>(L.Type) << 32 |
                           static_cast<uint32_t>(Offset);
      const uint16_t Next = static_cast<uint16_t>(Roots.size());
      auto Found = Seen.try_emplace(Key, Next);
      const uint16_t Index = Found.first->second;
      if (Found.second) {
        Roots.push_back({static_cast<int32_t>(Offset),
                         Derived ? Base : kNoBase, static_cast<uint8_t>(L.Reg),
                         static_cast<uint8_t>(L.Type), Derived});
      } else if (!Derived || Index == Base) {
        Roots[Index].Derived = false;
        Roots[Index].Base = kNoBase;
      } else if (Roots[Index].Derived && Roots[Index].Base == kNoBase) {
        Roots[Index].Base = Base;
      }
      if (!Derived) Base = Index;
    }
    return true;
  }

  // The roots of a call. Its locations are the three constants of the
  // statepoint, of which the last one counts the deopt operands, those
  // operands, and the pairs.
  static std::vector<Root> rootsOf(llvm::ArrayRef<Location> Locs) {
    std::vector<Root> Roots;
    bool Known = Locs.size() >= 3 &&
                 llvm::all_of(Locs.take_front(3), [](const Location &L) {
                   return L.Type == Location::Constant;
                 });
    if (Known) {
      const uint64_t NumDeopt = static_cast<uint64_t>(Locs[2].Offset);
      Locs = Locs.drop_front(3);
      Known = NumDeopt <= Locs.size();
      if (Known) {
        if (!addRawSlots(Locs.take_front(NumDeopt), Roots)) {
          Roots.assign(1, StackMapWriter::kUnlisted);
        }
        Known = addPairs(Locs.drop_front(NumDeopt), Roots);
      }
    }
    if (!Known) Roots.assign(1, StackMapWriter::kUnlisted);
    return Roots;
  }

  // The runtime does not look at the format of LLVM once it has found the other.
  [[noreturn]] static void fail() {
    llvm::report_fatal_error("HelixStackMapPrinter: unexpected stack map",
                             /*gen_crash_diag=*/false);
  }

  static const llvm::MCSymbol *returnOf(const llvm::MCExpr *Offset) {
    auto *Diff = llvm::dyn_cast<llvm::MCBinaryExpr>(Offset);
    if (!Diff || Diff->getOpcode() != llvm::MCBinaryExpr::Sub) return nullptr;
    auto *Return = llvm::dyn_cast<llvm::MCSymbolRefExpr>(Diff->getLHS());
    return Return ? &Return->getSymbol() : nullptr;
  }

public:
  bool emitStackMaps(llvm::StackMaps &SM, llvm::AsmPrinter &AP) override {
    const llvm::Triple &Target = AP.TM.getTargetTriple();
    if (Target.isOSBinFormatMachO() && !SM.getCSInfos().empty()) {
      // Only the runtime uses the table, by the name of its section, so a
      // linker that is asked to drop dead code would drop it as well.
      AP.OutStreamer->emitSymbolAttribute(
          AP.OutContext.getOrCreateSymbol(
              llvm::StringRef("__LLVM_StackMaps")),
          llvm::MCSA_NoDeadStrip);
    }
    if (!StackMapWriter::supports(Target) || !Target.isArch64Bit()) {
      return false;
    }
    StackMapWriter Writer(AP);
    size_t Next = 0;
    auto &Calls = SM.getCSInfos();
    for (const auto &Info : SM.getFnInfos()) {
      if (Info.second.RecordCount == 0) continue;
      if (Info.second.RecordCount > Calls.size() - Next ||
          !Info.first->isInSection()) {
        fail();
      }
      Writer.beginFunction(Info.first->getSection());
      for (uint64_t I = 0; I < Info.second.RecordCount; I++, Next++) {
        const llvm::StackMaps::CallsiteInfo &C = Calls[Next];
        const llvm::MCSymbol *Return = returnOf(C.CSOffsetExpr);
        if (!Return) fail();
        Writer.addCall(Return, C.CSOffsetExpr, Info.second.StackSize,
                       rootsOf(C.Locations));
      }
    }
    if (Next != Calls.size()) fail();
    SM.reset();
    Writer.finish();
    return true;
  }
};

/// Whether the code generator can be another program, which has no printer for
/// the format of this file. See HelixStandalone.cpp.
inline bool StandardStackMapsOnly = false;

// Has the finished functions of a module that asks for it use the strategy
// above. No pass that looks for the other one may run after this.
inline bool selectStackMapFormat(llvm::Module &M) {
  if (StandardStackMapsOnly || !M.getModuleFlag(kStackMapFlag)) return false;
  bool Changed = false;
  for (llvm::Function &F : M) {
    if (F.isDeclaration() || !F.hasGC() || F.getGC() != "statepoint-example") {
      continue;
    }
    F.setGC(kStackMapStrategy);
    Changed = true;
  }
  return Changed;
}

inline llvm::GCRegistry::Add<StackMapStrategy>
    RegisterStackMapStrategy(kStackMapStrategy, "Helix statepoints");
inline llvm::GCMetadataPrinterRegistry::Add<StackMapPrinter>
    RegisterStackMapPrinter(kStackMapStrategy, "Helix stack maps");

} // namespace helix

#endif // SCALANATIVE_HELIX_STACK_MAP_PRINTER_H

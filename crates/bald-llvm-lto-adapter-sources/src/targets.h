// Registers every LLVM target once: LTO compiles for them, and reading a
// module's symbols parses its assembly. The registries take no locks.
#pragma once
#include "llvm/Support/TargetSelect.h"

inline void registerTargets() {
  static const bool registered = [] {
    llvm::InitializeAllTargetInfos();
    llvm::InitializeAllTargets();
    llvm::InitializeAllTargetMCs();
    llvm::InitializeAllAsmPrinters();
    llvm::InitializeAllAsmParsers();
    return true;
  }();
  (void)registered;
}

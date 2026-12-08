//! Reproducers from open LLD issues (github.com/llvm/llvm-project) for
//! non-x86-64 ELF targets (Arm, AArch64, RISC-V, LoongArch), run against
//! Bald as `ld.lld`. The outputs cannot run on the host, so each test checks
//! them statically.
#![cfg(not(windows))]

mod aarch64;
mod arm;
mod lto;
mod riscv_loongarch;
mod support;

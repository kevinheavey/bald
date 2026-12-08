//! Reproducers from open LLD issues (github.com/llvm/llvm-project) for
//! non-x86-64 ELF targets, run against Bald as `ld.lld`. The outputs cannot
//! run on the host, so each is checked statically.
#![cfg(not(windows))]

mod arm_ppc_s390x;
mod lto;
mod riscv_loongarch;
mod scripts;
mod support;

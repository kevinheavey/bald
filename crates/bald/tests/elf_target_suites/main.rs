//! Whole-target ELF suites, one module per architecture or ABI variant.

mod arm32;
mod arm32_unwind_tables;
mod big_endian_variants;
mod libstdcxx_programs;
mod loongarch32;
mod loongarch64;
mod m68k;
mod ppc32;
mod ppc64_multi_toc;
mod ppc64be_elfv1;
mod ppc64be_elfv2;
mod ppc64le;
mod riscv32;
mod s390x;
mod sh4;
mod sparc64;
mod target_option_audit;

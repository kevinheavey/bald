//! Merging RISC-V ELF header flags across inputs.

use anyhow::{Result, bail};
use bald_elf_types::Arch;

// RISC-V ELF header flags. RVC and TSO describe capabilities and merge by
// union; the remaining public ABI fields must agree across every input.
const EF_RISCV_RVC: u32 = 0x0001;
const EF_RISCV_FLOAT_ABI: u32 = 0x0006;
const EF_RISCV_RVE: u32 = 0x0008;
const EF_RISCV_TSO: u32 = 0x0010;
const EF_RISCV_RV64ILP32: u32 = 0x0020;

/// Merge RISC-V processor flags according to the ELF psABI. Unknown bits
/// are treated as ABI selectors: accepting a disagreement would be unsafe.
pub fn merge_riscv_eflags(arch: Arch, flags: impl IntoIterator<Item = u32>) -> Result<u32> {
    // Bits no ABI defines are the first input's, as in GNU ld and lld.
    let union_mask = EF_RISCV_RVC | EF_RISCV_TSO;
    let mut flags = flags.into_iter().peekable();
    // RV64ILP32 names 64-bit code with 32-bit pointers; on an ELFCLASS32
    // object it describes a machine the file is not for.
    if matches!(arch, Arch::Riscv32 | Arch::Riscv32Be)
        && flags.peek().is_some_and(|first| first & EF_RISCV_RV64ILP32 != 0)
    {
        bail!("RV32 input claims the RV64ILP32 ABI");
    }
    let Some(first) = flags.next() else {
        return Ok(0);
    };
    let mut merged = first;
    for next in flags {
        if (first ^ next) & EF_RISCV_FLOAT_ABI != 0 {
            bail!("incompatible RISC-V floating-point ABIs in input files");
        }
        if (first ^ next) & EF_RISCV_RVE != 0 {
            bail!("cannot link RISC-V base and embedded ABIs together");
        }
        if (first ^ next) & EF_RISCV_RV64ILP32 != 0 {
            bail!("cannot link RISC-V LP64 and RV64ILP32 ABIs together");
        }
        merged |= next & union_mask;
    }
    Ok(merged)
}

//! Merging RISC-V ELF header flags across inputs.

use anyhow::Result;
use bald_elf_types::Arch;

// RISC-V ELF header flags. RVC and TSO describe capabilities and merge by
// union; the remaining public ABI fields must agree across every input.
const EF_RISCV_RVC: u32 = 0x0001;
const EF_RISCV_FLOAT_ABI: u32 = 0x0006;
const EF_RISCV_RVE: u32 = 0x0008;
const EF_RISCV_TSO: u32 = 0x0010;
const EF_RISCV_RV64ILP32: u32 = 0x0020;

/// The output's flags for a link of code objects (`code`; objects without
/// code make no ABI claim) and shared libraries (`dsos`). The libraries' float
/// ABI binds the calls made into them, so they are checked under ld.lld too
/// (LLD #51490, #143023), but ld.lld's header describes the linked code only.
/// GNU ld's `--no-warn-mismatch` leaves out each input whose float ABI or RVE
/// bit disagrees with the first's (ld.lld refuses it anyway).
pub fn merge_link_eflags<C>(
    arch: Arch,
    code: C,
    dsos: impl IntoIterator<Item = u32>,
    no_warn_mismatch: bool,
    ld_lld: bool,
) -> Result<u32>
where
    C: IntoIterator<Item = u32>,
    C::IntoIter: Clone,
{
    let relax = no_warn_mismatch && !ld_lld;
    let code = code.into_iter();
    let mut flags = code.clone().chain(dsos).peekable();
    let first = flags.peek().copied().unwrap_or(0);
    let selectors = EF_RISCV_FLOAT_ABI | EF_RISCV_RVE;
    let merged = merge_riscv_eflags(arch, flags.filter(|&next| !relax || (first ^ next) & selectors == 0))?;
    if ld_lld { merge_riscv_eflags(arch, code) } else { Ok(merged) }
}

/// Merge RISC-V processor flags according to the ELF psABI. Unknown bits
/// are treated as ABI selectors: accepting a disagreement would be unsafe.
pub fn merge_riscv_eflags(arch: Arch, flags: impl IntoIterator<Item = u32>) -> Result<u32> {
    combine(arch, flags).map_err(anyhow::Error::msg)
}

#[inline(always)]
fn combine(arch: Arch, flags: impl IntoIterator<Item = u32>) -> Result<u32, &'static str> {
    // Bits no ABI defines are the first input's, as in GNU ld and lld.
    let union_mask = EF_RISCV_RVC | EF_RISCV_TSO;
    let mut flags = flags.into_iter().peekable();
    // RV64ILP32 names 64-bit code with 32-bit pointers; on an ELFCLASS32
    // object it describes a machine the file is not for.
    if matches!(arch, Arch::Riscv32 | Arch::Riscv32Be)
        && flags.peek().is_some_and(|first| first & EF_RISCV_RV64ILP32 != 0)
    {
        return Err("RV32 input claims the RV64ILP32 ABI");
    }
    let Some(first) = flags.next() else {
        return Ok(0);
    };
    let mut merged = first;
    for next in flags {
        if (first ^ next) & EF_RISCV_FLOAT_ABI != 0 {
            return Err("incompatible RISC-V floating-point ABIs in input files");
        }
        if (first ^ next) & EF_RISCV_RVE != 0 {
            return Err("cannot link RISC-V base and embedded ABIs together");
        }
        if (first ^ next) & EF_RISCV_RV64ILP32 != 0 {
            return Err("cannot link RISC-V LP64 and RV64ILP32 ABIs together");
        }
        merged |= next & union_mask;
    }
    Ok(merged)
}

#[cfg(kani)]
mod proofs;

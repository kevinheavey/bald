//! The names that GNU ld takes after `-m` for Bald's targets on Linux.
use bald_args_state::{CommonState, OptimizationState};
use bald_elf_types::Arch;

/// The target of a name, and whether it is for programs without an operating system.
fn target(name: &str) -> Option<(Arch, bool)> {
    Some(match name {
        "elf_x86_64" => (Arch::X86_64, false),
        "elf32_x86_64" => (Arch::X32, false),
        "elf_i386" => (Arch::X86, false),
        "aarch64linux" => (Arch::Aarch64, false),
        "aarch64elf" => (Arch::Aarch64, true),
        "elf64lriscv" => (Arch::Riscv64, false),
        "elf64lppc" => (Arch::Ppc64, false),
        "elf64loongarch" => (Arch::LoongArch64, false),
        "armelf_linux_eabi" => (Arch::Arm, false),
        "elf64_s390" => (Arch::S390x, false),
        "m68kelf" => (Arch::M68k, false),
        "shlelf_linux" | "shlelf" => (Arch::Sh4, false),
        "elf32ppclinux" | "elf32ppc" => (Arch::Ppc32, false),
        "elf64_sparc" => (Arch::Sparc64, false),
        _ => return None,
    })
}

/// Select a target. The result says whether the name is one of these.
pub fn set(name: &str, common: &mut CommonState<'_>, optimization: &mut OptimizationState) -> bool {
    let Some((arch, bare)) = target(name) else { return false };
    optimization.args.emulation = Some(arch);
    optimization.args.osabi = None;
    optimization.args.arm.bare_metal = bare;
    optimization.emulation_error = None;
    common.generic_ppc = name == "elf32ppc";
    true
}

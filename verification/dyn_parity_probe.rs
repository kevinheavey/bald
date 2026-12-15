//! Use the same target definitions as the linker under test.
use bald_elf_arch_dynamic::{
    dtv_bias, r_abs64, r_copy, r_dtpmod, r_dtpoff, r_glob_dat, r_irelative, r_jump_slot, r_relative, r_tlsdesc,
    r_tpoff64,
};
use bald_elf_types::Arch;

fn main() {
    for arch in [
        Arch::X86_64,
        Arch::X86,
        Arch::Aarch64,
        Arch::Aarch64Be,
        Arch::Arm,
        Arch::ArmBe,
        Arch::Riscv64,
        Arch::Riscv64Be,
        Arch::Riscv32,
        Arch::Riscv32Be,
        Arch::Sh4,
        Arch::Sh4Be,
        Arch::S390x,
        Arch::LoongArch64,
        Arch::LoongArch32,
        Arch::Ppc64,
        Arch::Ppc64Be,
        Arch::Ppc64V1,
        Arch::Ppc32,
        Arch::Sparc64,
        Arch::M68k,
    ] {
        let flags = match arch {
            Arch::Ppc64 | Arch::Ppc64Be => 2,
            Arch::Ppc64V1 => 1,
            Arch::Sh4 | Arch::Sh4Be => 9,
            Arch::Arm | Arch::ArmBe => 0x05000000,
            Arch::LoongArch64 | Arch::LoongArch32 => 0x43,
            _ => 0,
        };
        println!(
            "{arch:?} {} {} {} {flags} {} {} {} {} {} {} {} {} {} {} {} {}",
            arch.e_machine(),
            arch.word_size(),
            u8::from(arch.big_endian()),
            u8::from(!arch.uses_rela()),
            r_relative(arch),
            r_abs64(arch),
            r_glob_dat(arch),
            r_jump_slot(arch),
            r_copy(arch),
            r_irelative(arch),
            r_tpoff64(arch),
            r_tlsdesc(arch),
            r_dtpmod(arch),
            r_dtpoff(arch),
            dtv_bias(arch),
        );
    }
}

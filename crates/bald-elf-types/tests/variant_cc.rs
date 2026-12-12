use bald_elf_types::{Arch, VariantCc};
#[test]
fn variant_tags_are_independent_of_width_and_endianness() {
    for arch in [Arch::Riscv32, Arch::Riscv64, Arch::Riscv32Be, Arch::Riscv64Be] {
        assert_eq!(arch.variant_cc(), Some(VariantCc::Riscv));
    }
    for arch in [Arch::Aarch64, Arch::Aarch64Be] {
        assert_eq!(arch.variant_cc(), Some(VariantCc::Aarch64));
    }
    assert_eq!(Arch::X86_64.variant_cc(), None);
}

use bald_elf_loongarch::rtype_name;

#[test]
fn sparse_names_and_legacy_stack_range() {
    assert_eq!(rtype_name(14), "R_LARCH_TLS_DESC64");
    assert_eq!(rtype_name(21), "R_LARCH_MARK_PCREL");
    for number in 22..=46 {
        assert_eq!(rtype_name(number), "R_LARCH_SOP_* (stack-based)");
    }
    assert_eq!(rtype_name(47), "R_LARCH_ADD8");
    assert_eq!(rtype_name(139), "R_LARCH_TLS_DESC_PCADD_LO12");
    for number in [15, 19, 59, 63, 140, u32::MAX] {
        assert_eq!(rtype_name(number), "an unknown LoongArch relocation");
    }
}

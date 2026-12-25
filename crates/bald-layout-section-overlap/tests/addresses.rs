#[test]
fn a_section_that_ends_at_the_top_of_memory_still_overlaps() {
    use bald_elf_types::{Arch, SHF_ALLOC, SHF_WRITE, SHT_NOBITS};
    use bald_layout_merge_types::OutputSectionId;
    // GNU ld accepts a section whose last byte is the last address. Its end is 2^64.
    let section = |name: &[u8], addr: u64, size: u64| {
        bald_test_support_output_section::section(name, SHF_ALLOC | SHF_WRITE, SHT_NOBITS, size, 1, addr)
    };
    let order: Vec<_> = (0..2).map(OutputSectionId::from_u32).collect();
    let top = 0xffff_ffff_ffff_f000;
    for (second, overlaps) in [(top + 0x800, true), (top - 0x800, false)] {
        let mut outsecs = vec![section(b".top", top, 0x1000), section(b".other", second, 0x800)];
        let policy = (false, false, false);
        let result = bald_layout_section_overlap::check_sections(
            &Default::default(),
            &mut outsecs,
            &order,
            (true, Arch::X86_64),
            policy,
            None,
        );
        assert_eq!(result.is_err(), overlaps, "{second:x}");
        if let Err(error) = result {
            assert!(error.to_string().contains("[fffffffffffff000,ffffffffffffffff]"), "{error}");
        }
    }
}

#[test]
fn empty_elf32_sections_at_the_end_of_the_address_space_wrap() {
    use bald_elf_types::{Arch, SHF_ALLOC, SHF_EXECINSTR, SHT_PROGBITS};
    use bald_layout_merge_types::{OutputSection, OutputSectionId};
    let section = |name: &[u8], addr: u64, size: u64| OutputSection {
        script_name_primary: false,
        ..bald_test_support_output_section::section(name, SHF_ALLOC | SHF_EXECINSTR, SHT_PROGBITS, size, 4, addr)
    };
    let order: Vec<_> = (0..2).map(OutputSectionId::from_u32).collect();
    let mut outsecs = vec![section(b".reset", 0xffff_fff0, 0x10), section(b".text", 1 << 32, 0)];
    bald_layout_section_overlap::check_sections(
        &Default::default(),
        &mut outsecs,
        &order,
        (true, Arch::X86),
        (false, false, false),
        None,
    )
    .unwrap();
    assert_eq!((outsecs[1].addr, outsecs[1].lma.get()), (0, 0));
    // A section with contents past the end still does not fit.
    let mut outsecs = vec![section(b".reset", 0xffff_fff0, 0x11)];
    let order = [OutputSectionId::from_u32(0)];
    assert!(
        bald_layout_section_overlap::check_sections(
            &Default::default(),
            &mut outsecs,
            &order,
            (true, Arch::X86),
            (false, false, false),
            None
        )
        .is_err()
    );
}

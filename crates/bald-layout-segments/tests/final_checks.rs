//! Checks on finished addresses: overlaps, TLS runs and header counts.
use bald_address_domains::FileOffset;
#[test]
fn final_elf_program_header_count_stops_before_pn_xnum() {
    use bald_layout_segments::validate_elf_program_header_count as validate;
    assert!(validate(u64::from(u16::MAX) - 1).is_ok());
    assert!(validate(u64::from(u16::MAX)).is_err());
}

#[test]
fn tls_sections_placed_apart_in_memory_are_not_adjacent() {
    use bald_elf_types::{SHF_ALLOC, SHF_TLS, SHF_WRITE, SHT_NOBITS, SHT_PROGBITS};
    use bald_layout_merge_types::{OutputSection, OutputSectionId};
    let section = |name: &[u8], tls: bool, sh_type: u32, addr: u64| OutputSection {
        script_name_primary: false,
        ..bald_test_support_output_section::section(
            name,
            SHF_ALLOC | SHF_WRITE | if tls { SHF_TLS } else { 0 },
            sh_type,
            8,
            4,
            addr,
        )
    };
    let order: Vec<_> = (0..3).map(OutputSectionId::from_u32).collect();
    let mut outsecs = vec![
        section(b".tdata", true, SHT_PROGBITS, 0x403000),
        section(b".tbss", true, SHT_NOBITS, 0x403008),
        section(b".init_array", false, SHT_PROGBITS, 0x403008),
    ];
    assert!(bald_layout_segments::validate_tls_adjacent_in(&outsecs, &order, false, None).is_ok());
    // An aligned `.tbss` takes no room: `.init_array` starts below it.
    for align in [64, 512, 4096, 8192] {
        outsecs[1].align = align;
        outsecs[1].addr = 0x403008u64.next_multiple_of(align);
        assert!(bald_layout_segments::validate_tls_adjacent_in(&outsecs, &order, false, None).is_ok());
    }
    // `--section-start=.tbss=0x600000`.
    outsecs[1].addr = 0x600000;
    let err = bald_layout_segments::validate_tls_adjacent_in(&outsecs, &order, false, None).unwrap_err();
    assert!(err.to_string().contains(".init_array"), "{err}");
}

#[test]
fn non_alloc_tls_at_zero_wraps_the_thread_pointer() {
    use bald_elf_types::{Arch, SHF_TLS, SHT_PROGBITS};
    use bald_layout_merge_types::OutputSection;
    // `.section .tdbg,"T"`: GNU ld and lld put PT_TLS at 0.
    let outsecs = [OutputSection {
        script_name_primary: false,
        offset: FileOffset::new(0xec),
        ..bald_test_support_output_section::section(b".tdbg", SHF_TLS, SHT_PROGBITS, 4, 1, 0)
    }];
    for (arch, tcb) in [(Arch::Aarch64, 16), (Arch::Arm, 8), (Arch::Sh4, 8)] {
        let (tls, tp) = bald_layout_segments::tls_layout_in(&outsecs, arch, 0x1000, (false, &[]));
        assert_eq!((tls.unwrap().vaddr, tp), (0, 0u64.wrapping_sub(tcb)));
    }
}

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
        let result =
            bald_layout_segments::validate_section_addresses(&mut outsecs, &order, true, Arch::X86_64, policy, None);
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
    bald_layout_segments::validate_section_addresses(
        &mut outsecs,
        &order,
        true,
        Arch::X86,
        (false, false, false),
        None,
    )
    .unwrap();
    assert_eq!((outsecs[1].addr, outsecs[1].lma.get()), (0, 0));
    // A section with contents past the end still does not fit.
    let mut outsecs = vec![section(b".reset", 0xffff_fff0, 0x11)];
    let order = [OutputSectionId::from_u32(0)];
    assert!(
        bald_layout_segments::validate_section_addresses(
            &mut outsecs,
            &order,
            true,
            Arch::X86,
            (false, false, false),
            None
        )
        .is_err()
    );
}

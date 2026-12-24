//! The default layout has its own loop. It must group like the one for scripts and placed sections.
use bald_args_elf::Magic;
use bald_elf_types::{Arch, PF_R, PF_W, PF_X, SHF_ALLOC, SHF_EXECINSTR, SHF_TLS, SHF_WRITE, SHT_NOBITS, SHT_PROGBITS};
use bald_layout_merge_types::OutputSectionId;
use bald_layout_segments::build_load_segments;
use bald_test_support_output_section::section;

#[test]
fn an_option_that_places_no_section_changes_no_load() {
    // This name is in no layout, so the general loop runs without a reason to split.
    let unrelated = [("absent".to_owned(), 0x1234)];
    let kinds: Vec<(u64, u32)> = [0, SHF_WRITE, SHF_EXECINSTR, SHF_WRITE | SHF_EXECINSTR, SHF_WRITE | SHF_TLS]
        .into_iter()
        .flat_map(|flags| [(SHF_ALLOC | flags, SHT_PROGBITS), (SHF_ALLOC | flags, SHT_NOBITS)])
        .chain([(0, SHT_PROGBITS)])
        .collect();
    let mut groups = std::collections::BTreeSet::new();
    for case in 0..kinds.len().pow(4) {
        let sections: Vec<_> = (0..4)
            .map(|digit| {
                let (flags, sh_type) = kinds[case / kinds.len().pow(digit) % kinds.len()];
                section(b".own", flags, sh_type, u64::from(digit % 2), 1, 0)
            })
            .collect();
        let order: Vec<_> = (0..4).map(OutputSectionId::from_u32).collect();
        for policy in 0..8 {
            let [rosegment, xosegment, scriptless] = [policy & 1 != 0, policy & 2 != 0, policy & 4 != 0];
            let group = |starts: &[(String, u64)]| {
                let (segments, _) = build_load_segments(
                    &bald_args_diagnostics::Diagnostics::default(),
                    &sections,
                    &order,
                    (Magic::Normal, Arch::X86_64, false),
                    rosegment,
                    0x1000,
                    starts,
                    (false, false, xosegment),
                    (false, None, scriptless, 0x400000),
                );
                segments.iter().map(|s| (s.first, s.last, s.flags)).collect::<Vec<_>>()
            };
            let found = group(&[]);
            assert_eq!(found, group(&unrelated), "case {case}, policy {policy}");
            groups.insert(found.len());
        }
    }
    assert_eq!(groups, (0..=4).collect());
}

#[test]
fn an_empty_section_of_code_makes_no_data_executable() {
    let code = |size| section(b".text", SHF_ALLOC | SHF_EXECINSTR, SHT_PROGBITS, size, 1, 0);
    let order: Vec<_> = (0..3).map(OutputSectionId::from_u32).collect();
    // GNU ld merges the three for -z noseparate-code, -n and -N.
    for (magic, writable) in [(Magic::Normal, 0), (Magic::NMagic, SHF_WRITE), (Magic::OMagic, SHF_WRITE)] {
        let flags = |size| {
            let constant = section(b".rodata", SHF_ALLOC, SHT_PROGBITS, 8, 8, 0);
            let data = section(b".own", SHF_ALLOC | writable, SHT_PROGBITS, 8, 8, 0);
            let (segments, _) = build_load_segments(
                &bald_args_diagnostics::Diagnostics::default(),
                &[constant, code(size), data],
                &order,
                (magic, Arch::Aarch64, false),
                false,
                0x1000,
                &[],
                (false, false, false),
                (false, None, true, 0x400000),
            );
            assert_eq!(segments.len(), 1, "{magic:?}");
            segments[0].flags
        };
        let readable = if writable == 0 { PF_R } else { PF_R | PF_W };
        assert_eq!((flags(0), flags(4)), (readable, readable | PF_X), "{magic:?}");
    }
}

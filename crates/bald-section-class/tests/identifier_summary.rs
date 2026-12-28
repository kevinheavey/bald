use bald_elf_abi::Shdr;
use bald_elf_types::{SHF_ALLOC, SHF_LINK_ORDER};
use bald_section_class::features::{NameFacts, SectionFeatures};
use bytemuck::Zeroable;

#[test]
fn rejecting_all_marker_targets_requires_a_complete_empty_summary() {
    for flags in [0, SHF_ALLOC, SHF_ALLOC | SHF_LINK_ORDER] {
        let header = Shdr { sh_flags: flags, ..Shdr::zeroed() };
        for byte in 0..=u8::MAX {
            let mut features = SectionFeatures::default();
            let mut names = NameFacts::default();
            names.observe(&header, b".text\0");
            assert!(features.may_have_identifiers());
            features.finish_names(names);
            assert!(!features.may_have_identifiers());
            let name = [byte, 0];
            names.observe(&header, &name);
            features.finish_names(names);
            assert_eq!(features.may_have_identifiers(), byte.is_ascii_alphabetic() || byte == b'_');
            assert_eq!(features.may_have_identifiers(), features.may_have_identifier(&name));
        }
    }
}

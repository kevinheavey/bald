use bald_layout_merge_types::OutputSectionId;
use bald_layout_section_init::empty_section;

#[test]
fn script_indices_and_combined_hosts_have_disjoint_encodings() {
    let mut section = empty_section(b"test", 0, 0);
    assert_eq!(size_of_val(&section.script_command), 4);
    for index in [0, 0x7fff_fffe] {
        section.set_script_index(index);
        assert_eq!(section.script_index(), Some(index));
        assert_eq!(section.combined_host(), None);
        let host = OutputSectionId::from_usize_unchecked(index);
        section.script_name_primary = true;
        section.combine_with::<true>(host);
        assert!(section.inputs.combined_tail());
        assert!(!section.script_name_primary);
        assert_eq!(section.script_index(), None);
        assert_eq!(section.combined_host(), Some(host));
        section.combine_with::<false>(host);
        assert!(!section.inputs.combined_tail());
        assert_eq!(section.combined_host(), Some(host));
    }
}

#[test]
#[should_panic(expected = "script command overlaps")]
fn command_cannot_become_a_host() {
    empty_section(b"test", 0, 0).set_script_index(0x7fff_ffff);
}

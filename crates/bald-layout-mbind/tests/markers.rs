use bald_layout_mbind::name_marker;
use bald_layout_merge_types::OutputSectionId;
use bald_layout_script_types::OutSecs;

#[test]
fn start_stop_names_keep_the_first_valid_binding() {
    let mut outputs = OutSecs::default();
    let first = OutputSectionId::from_u32(0);
    for name in [b"data".as_slice(), b"_", b"_a1", b"A_2"] {
        name_marker(&mut outputs, name, first);
        name_marker(&mut outputs, name, OutputSectionId::from_u32(1));
        assert_eq!(outputs.by_name.get(name), Some(&first));
    }
    for name in [b"".as_slice(), b"1a", b".a", b"foo.bar", b"a\xff"] {
        name_marker(&mut outputs, name, first);
        assert!(!outputs.by_name.contains_key(name));
    }
}

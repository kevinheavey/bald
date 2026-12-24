use bald_layout_script_empty::pass::PassIndex;

#[test]
fn a_section_is_asked_about_once() {
    let index = PassIndex::default();
    for (section, answer) in [(3, true), (0, false), (7, false), (1, true)] {
        assert_eq!(index.stripped(section, || answer), answer);
        assert_eq!(index.stripped(section, || unreachable!()), answer);
    }
}

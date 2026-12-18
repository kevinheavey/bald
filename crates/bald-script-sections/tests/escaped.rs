use bald_script_claim::Claim;
use bald_script_sections::{Command, InputSpec, InputSpecId, Place, Sections};
use bald_script_sort_kind::{FileSort, SortKind};

fn sections(pattern: &str) -> Sections {
    let mut spec = InputSpec::new(InputSpecId::from_u32(0), bald_script_file_match::FilePattern::parse("*"));
    spec.add_section(pattern, vec![]);
    Sections::from_parsed(
        vec![Command::Discard(vec![spec].into())],
        vec![(false, SortKind::None, FileSort::None)],
        Vec::new(),
        vec![],
        vec![],
        vec![],
    )
}
#[test]
fn escaped_short_prefix_bypasses_the_bucket_filter() {
    assert!(matches!(sections(r".a\b*").place("a.o", b".abtail", 0), Some(Place::Discard)));
}
#[test]
fn escaped_short_prefix_bypasses_the_bloom_filter() {
    assert!(matches!(sections(r"ab\c*").place("a.o", b"abctail", 0), Some(Place::Discard)));
}
#[test]
fn escaped_long_prefix_retains_bucketing() {
    assert!(matches!(sections(r".text\**").place("a.o", b".text*tail", 0), Some(Place::Discard)));
    assert!(sections(r".text\**").place("a.o", b".texttail", 0).is_none());
}

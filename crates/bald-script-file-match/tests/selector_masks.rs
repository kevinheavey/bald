use bald_script_file_match::{FilePattern, ScopedExclusions};

#[test]
fn native_selector_table() {
    let a = bald_input_origin::Origin::default().with_archive_name_len(1);
    let files =
        [bald_input_origin::Origin::default().source("a"), a.source("a(a)"), a.source("a(b)"), a.source("b(a)")];
    for (slot, (text, gnu, llvm)) in [
        ("a", (15, 15), (1, 1)),
        ("b", (12, 12), (0, 0)),
        (":a", (1, 1), (1, 0)),
        ("a:", (6, 6), (6, 0)),
        ("a:a", (2, 2), (2, 2)),
        ("a:b", (4, 4), (4, 4)),
        ("a*", (11, 15), (7, 7)),
        ("a", (0, 0), (0, 0)),
    ]
    .into_iter()
    .enumerate()
    {
        for lld in [false, true] {
            let mut selector = FilePattern::parse_bytes_for(text.as_bytes(), lld, false).unwrap();
            let mut exclusion = FilePattern::parse_exclusion(text.as_bytes(), lld, false).unwrap();
            if slot == 7 {
                selector.bind_registration(std::sync::Arc::from([]));
                exclusion.bind_registration(std::sync::Arc::from([]));
            }
            let mut scopes = ScopedExclusions::default();
            scopes.add_section(1, vec![FilePattern::parse_exclusion(b"z", lld, false).unwrap(), exclusion]);
            let (select, exclude) = if lld { llvm } else { gnu };
            for (i, file) in files.iter().copied().enumerate() {
                assert_eq!(selector.matches(file), select & (1 << i) != 0, "selector {text} {lld} {i}");
                assert_eq!(scopes.section_matches(1, file), exclude & (1 << i) == 0, "exclude {text} {lld} {i}");
                assert!(scopes.section_matches(0, file));
            }
        }
    }
}

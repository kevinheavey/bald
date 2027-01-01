use bald_input_cache_notes::archives::Archives;

#[test]
fn repeated_paths_and_duplicate_member_names_keep_their_occurrences() {
    let reports = Archives::default();
    let first = ["lib.a(same.o)".to_owned(), "lib.a(same.o)".to_owned()];
    let second = ["lib.a(same.o)".to_owned(), "lib.a(same.o)".to_owned()];
    reports.record("lib.a", 2, second.iter().map(String::as_str));
    reports.record("empty.a", 1, std::iter::empty());
    reports.record("lib.a", 0, first.iter().map(String::as_str));
    let keys = [&first[0], &second[1]].map(|name| (name.as_ptr() as usize, name.len()));
    assert_eq!(
        reports.counts(keys.into_iter()),
        [("lib.a".into(), 2, 1), ("empty.a".into(), 0, 0), ("lib.a".into(), 2, 1)]
    );
}

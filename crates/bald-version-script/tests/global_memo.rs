use bald_version_script::{ExportVersion, VersionScript};

#[test]
fn global_memo_preserves_readers_and_distinct_table_behavior() {
    let script = VersionScript::parse("V { global: a; local: *; };").unwrap();
    let globals = [0u8; 3];
    let node = Some(ExportVersion::Node(0));
    assert_eq!(script.classify_global::<false>((globals.as_ptr() as usize, globals.len()), 0, b"a"), node);
    // A previous reader must not remember its answer as a writer would.
    assert_eq!(script.classify_global::<true>((globals.as_ptr() as usize, globals.len()), 0, b"b"), None);
    assert_eq!(script.classify_global::<false>((globals.as_ptr() as usize, globals.len()), 0, b"a"), None);
    assert_eq!(script.classify_global::<true>((globals.as_ptr() as usize, globals.len()), 1, b"b"), None);
    assert_eq!(script.classify_global::<false>((globals.as_ptr() as usize, globals.len()), 1, b"a"), None);
    assert_eq!(script.classify_global::<false>(([0u8; 2].as_ptr() as usize, 2), 1, b"a"), node);
}

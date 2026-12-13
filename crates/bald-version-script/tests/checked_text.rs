use bald_version_script::{ExportVersion, VersionScript};

#[test]
fn checked_source_is_borrowed_and_replacement_gets_its_own_parse() {
    let input = b"A { global: old; };".to_vec();
    let ptr = input.as_ptr();
    let first = VersionScript::check_syntax_owned(input, false).unwrap();
    assert_eq!(first.bytes().as_ptr(), ptr);
    let second = VersionScript::check_syntax_owned(b"B { global: new; };".to_vec(), false).unwrap();
    let mut script = first.into_script(false).unwrap();
    second.append_to(&mut script).unwrap();
    assert_eq!(script.classify(b"old"), Some(ExportVersion::Node(0)));
    assert_eq!(script.classify(b"new"), Some(ExportVersion::Node(1)));
}

#[test]
fn changing_grammar_rechecks_the_source() {
    let input = b"A { global: x; }; A { global: y; };".to_vec();
    let checked = VersionScript::check_syntax_owned(input, true).unwrap();
    assert!(checked.clone().into_script(true).is_ok());
    assert!(checked.into_script(false).unwrap_err().to_string().contains("duplicate version tag"));
}

#[test]
fn edits_refresh_memo_and_indexes_without_changing_shared_nodes() {
    let globals = [b"a".as_slice(), b"b".as_slice()];
    for lld in [false, true] {
        let mut script = VersionScript::parse_with("A { global: a; };", lld).unwrap();
        let original = script.clone();
        assert_eq!(original.nodes().as_ptr(), script.nodes().as_ptr());
        let cached = |s: &VersionScript| s.classify_global::<true>(&globals, 0);
        assert_eq!(cached(&script), Some(ExportVersion::Node(0)));
        script = script.with_default_version("default");
        assert_eq!(cached(&script), Some(ExportVersion::Node(1)));
        let next = |s: &VersionScript| s.classify_global::<true>(&globals, 1);
        assert_eq!(next(&script), Some(ExportVersion::Node(0)));
        script.append_text(r#"B { global: b; extern "C++" { "f()"; }; local: hidden; };"#).unwrap();
        assert_eq!(next(&script), Some(ExportVersion::Node(2)));
        assert_eq!(script.exact_local_node(b"hidden"), Some(2));
        assert_eq!(script.classify(b"_Z1fv"), Some(ExportVersion::Node(2)));
        assert_eq!(script.lld(), lld);
        assert_eq!(cached(&original), Some(ExportVersion::Node(0)));
        assert_eq!(original.exact_global_node(b"b"), None);
        assert_eq!(original.exact_local_node(b"hidden"), None);
    }
}

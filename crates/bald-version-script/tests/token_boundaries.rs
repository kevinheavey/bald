use bald_version_script::{DynamicList, ExportVersion, VersionScript};
#[test]
fn quoted_backslashes_remain_identity_bytes() {
    for lld in [false, true] {
        for name in [r"f\oo", r"f\\oo", "foo", "名字"] {
            let script = VersionScript::parse_with(&format!("{{ global: \"{name}\"; local: *; }};"), lld).unwrap();
            assert_eq!(script.classify(name.as_bytes()), Some(ExportVersion::Node(0)));
            if name != "foo" {
                assert_eq!(script.classify(b"foo"), None);
            }
        }
    }
}
#[test]
fn hash_comments_and_all_ascii_separators() {
    for lld in [false, true] {
        for text in ["{ global: foo#bar\n; local: *; };", "{ global: foo#\n; local: *; };"] {
            let script = VersionScript::parse_with(text, lld).unwrap();
            assert_eq!(script.classify(b"foo"), Some(ExportVersion::Node(0)));
            assert_eq!(script.classify(b"foo#bar"), None);
        }
        for separator in [' ', '\t', '\r', '\n', '\u{b}', '\u{c}'] {
            for text in [
                format!("{{ global: {separator}foo; local: *; }};"),
                format!("{{ global: foo{separator}; local: *; }};"),
            ] {
                let script = VersionScript::parse_with(&text, lld).unwrap();
                assert_eq!(script.classify(b"foo"), Some(ExportVersion::Node(0)));
            }
        }
    }
    for name in ["foo#bar", "foo\u{b}", "foo\u{c}", r"f\oo"] {
        let mut list = DynamicList::default();
        list.add_file(&format!("{{ \"{name}\"; }};")).unwrap();
        assert!(list.matches(name.as_bytes(), false));
    }
}
#[test]
fn collating_elements_follow_frontend_policy() {
    for (pattern, lld) in [("[[.a.]]foo", false), ("[[.a.]]foo", true), ("[[=a=]]foo", true)] {
        let script = VersionScript::parse_with(&format!("{{ global: {pattern}; local: *; }};"), lld).unwrap();
        assert_eq!(script.classify(b"afoo").is_some(), !lld);
        assert_eq!(script.classify(b"bfoo"), None);
    }
    // GNU ld ignores the `=` in a script, which leaves three words.
    assert!(VersionScript::parse("{ global: [[=a=]]foo; local: *; };").is_err());
}

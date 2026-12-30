use bald_version_script::{DynamicList, ExportVersion, VersionScript};
#[test]
fn gnu_ignored_bytes_end_words() {
    for byte in ["~", "%", "&", "|", "+", "=", "<", ">", "(", ")", "@", "'", "`", "/"] {
        let script = VersionScript::parse(&format!("V {{ global: foo{byte}; local: bar{byte}; }};")).unwrap();
        assert_eq!(script.classify(b"foo"), Some(ExportVersion::Node(0)), "{byte}");
        assert_eq!(script.classify(b"bar"), None, "{byte}");
    }
}
#[test]
fn anonymous_exact_patterns_precede_named_nodes() {
    let mut script = VersionScript::parse_with("V { global: foo; };", true).unwrap();
    script.append_text("{ global: foo; };").unwrap();
    assert_eq!(script.classify(b"foo"), Some(ExportVersion::Node(1)));
}
#[test]
fn command_patterns_normalize_collating_elements() {
    for pattern in ["f[[.o.]]o", "f[[=o=]]o", "f[[.*.]]o"] {
        let mut list = DynamicList::default();
        list.add_str_for(pattern, false).unwrap();
        assert!(list.matches(if pattern.contains(".*.") { b"f*o" } else { b"foo" }, false));
    }
}

#[test]
fn section_patterns_preserve_bytes_without_script_lexing() {
    let mut script = VersionScript::default();
    script.append_export_patterns(b"V", vec![b"name with space*".to_vec(), b"a;b".to_vec()]).unwrap();
    assert_eq!(script.classify(b"name with spaces"), Some(ExportVersion::Node(0)));
    assert_eq!(script.classify(b"a;b"), Some(ExportVersion::Node(0)));
    assert_eq!(script.classify(b"a"), None);
}

/// GNU ld and glibc: an equivalence class starts no range, and a bracket
/// that nothing closes stands for itself before a class with a symbol in it.
#[test]
fn collating_elements_are_left_to_the_matcher() {
    let matched = |pattern: &str| {
        let mut list = DynamicList::default();
        list.add_str_for(pattern, false).unwrap();
        ["ax", "bx", "-x", "[ax", "[.x"]
            .into_iter()
            .filter(|name| list.matches(name.as_bytes(), false))
            .collect::<Vec<_>>()
    };
    assert_eq!(matched("[[=a=]-c]x"), ["ax", "-x"]);
    assert_eq!(matched("[[.a.]-c]x"), ["ax", "bx"]);
    assert_eq!(matched("[[.a.]x"), ["[ax", "[.x"]);
}

/// GNU ld 2.42 and 2.44: brackets do not keep a word together.
#[test]
fn unquoted_words_end_inside_brackets() {
    let script = VersionScript::parse("V { global: a; [b; c]; local: *; };").unwrap();
    for name in ["b", "c", ";"] {
        assert_eq!(script.classify(name.as_bytes()), None, "{name}");
    }
    assert_eq!(script.classify(b"[b"), Some(ExportVersion::Node(0)));
    assert_eq!(script.classify(b"c]"), Some(ExportVersion::Node(0)));
    assert!(VersionScript::parse("V { global: a; [b c]; local: *; };").is_err());
    assert!(VersionScript::parse("V { global: [b,c]; local: *; };").is_err());
}

use bald_symbol_pattern::Pattern;
#[test]
fn byte_policies_preserve_literal_escapes_globs_and_expression_identity() {
    let escaped = Pattern::parse_bytes(b"foo\xff\\*", false).unwrap();
    assert_eq!(escaped.exact_name(), Some(b"foo\xff*".as_slice()));
    assert!(!escaped.is_wildcard());
    let glob = Pattern::parse_bytes(b"foo\xff*", false).unwrap();
    assert!(glob.matches(b"foo\xfftail"));
    assert!(!glob.matches(b"foo\xef\xbf\xbdtail"));
    assert_eq!(glob.expression_bytes().as_ref(), b"foo\xff*");
    assert!(Pattern::parse_bytes(b"foo\xff[", true).is_err());
}

#[test]
fn metacharacters_in_names_do_not_change_pattern_semantics() {
    for (pattern, name, expected) in [
        ("*?a", &b"*bca"[..], true),
        ("*?a", b"**a", true),
        ("[a]", b"[a]", false),
        ("[!a]", b"[!a]", false),
        ("[[]", b"[", true),
        ("*[[]", b"prefix[", true),
        ("[a-c]", b"b", true),
        ("[!a]", b"[", true),
        ("?", b"*", true),
        ("*?a", b"*a", true),
        ("*?a", b"*b", false),
    ] {
        assert_eq!(Pattern::parse(pattern).matches(name), expected, "pattern {pattern:?}, name {name:?}");
    }
}

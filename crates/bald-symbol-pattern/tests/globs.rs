use bald_symbol_pattern::{Pattern, matches_wildcard_bytes as glob_match};

#[test]
fn literal_star_patterns_match_general_globs() {
    // Exhaustive short patterns and arbitrary-byte names cover anchoring,
    // empty/repeated stars, overlapping literal runs and non-UTF-8 names.
    let words = |alphabet: &[u8], limit: usize| {
        let mut all = vec![Vec::new()];
        let mut layer = vec![Vec::new()];
        for _ in 0..limit {
            layer = layer
                .iter()
                .flat_map(|word| {
                    alphabet.iter().map(move |&b| {
                        let mut next = word.clone();
                        next.push(b);
                        next
                    })
                })
                .collect();
            all.extend(layer.clone());
        }
        all
    };
    for pat in words(b"ab*", 5) {
        let pattern = Pattern::parse(std::str::from_utf8(&pat).unwrap());
        for name in words(&[b'a', b'b', b'*', b'[', 0xff], 4) {
            assert_eq!(pattern.matches(&name), glob_match(&pat, &name), "pattern {pat:?}, name {name:?}");
        }
    }
}

#[test]
fn escapes_without_wildcards_are_exact_names() {
    for (pattern, name) in [(r"a\*b", "a*b"), (r"fo\o", "foo"), (r"x\\y", r"x\y"), (r"z\", r"z\")] {
        assert!(matches!(Pattern::parse(pattern), Pattern::Exact(ref n) if n == name), "{pattern}");
    }
    assert!(Pattern::parse(r"a\**").is_wildcard());
    assert!(Pattern::parse(r"a\**").matches(b"a*bc"));
}

#[test]
fn glob_matching() {
    assert!(glob_match(b"*", b"anything"));
    assert!(glob_match(b"foo_*", b"foo_bar"));
    assert!(!glob_match(b"foo_*", b"bar_foo"));
    assert!(glob_match(b"a?c", b"abc"));
    assert!(glob_match(b"[a-c]x", b"bx"));
    assert!(!glob_match(b"[a-c]x", b"dx"));
    assert!(glob_match(b"_ZN*", b"_ZN3fooEv"));
}

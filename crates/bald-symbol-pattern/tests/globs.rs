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

/// What glibc's `fnmatch`, and so GNU ld, makes of classes that are broken.
#[test]
fn broken_classes_match_as_in_glibc() {
    for (pattern, name, matches) in [
        ("[ab", "[ab", true),
        // The range has no end, so no character matches unless one did before.
        ("[a-", "[a-", false),
        ("[[-", "[[-", true),
        ("[^[-", "[^[-", true),
        ("*[[-", "x[[-", true),
        ("*[a-", "x[a-", false),
        ("[[.ab.]c]", "[[.ab.]c]", false),
        ("[[.a", "[[.a", false),
        ("[x[.ab.]c]", "x", true),
        ("[x[.ab.]c]", "c", false),
        ("[!x[.ab.]c]", "x", false),
        ("[a-[.bc.]d]", "d", false),
        ("[[=]", "=", true),
        ("[a[=b]", "b", true),
        ("[[=a=]-c]", "b", false),
        ("[[=a=]-c]", "-", true),
        ("[X-[=]", "=", true),
        ("[X-[=]", "Z", true),
        ("[[:z:]]", "z]", true),
        ("[[:nope:]a]", "a", false),
        ("[a[:nope:]b]", "a", true),
        ("[a[:nope:]b]", "b", false),
    ] {
        assert_eq!(Pattern::parse(pattern).matches(name.as_bytes()), matches, "{pattern} {name}");
    }
}

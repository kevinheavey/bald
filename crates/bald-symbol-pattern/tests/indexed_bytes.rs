use bald_symbol_pattern::bytes::{BytePattern, PatternSet};

#[test]
fn indexed_exact_and_glob_lists_keep_byte_identity_and_empty_list_semantics() {
    let mut patterns: Vec<_> = (0..1000).map(|i| BytePattern::from(format!("_symbol_{i}"))).collect();
    patterns.extend([
        BytePattern::new(b"_raw\xff".to_vec()),
        BytePattern::from("_prefix*"),
        BytePattern::from("_class[ab]?"),
        BytePattern::from("_symbol_7"),
    ]);
    for size in [0, 1, 8, 9, patterns.len()] {
        let patterns = &patterns[..size];
        let indexed = PatternSet::new(patterns);
        for candidate in [
            b"".as_slice(),
            b"_symbol_0",
            b"_symbol_7",
            b"_symbol_999",
            b"_symbol_1000",
            b"_raw\xff",
            b"_raw\xfe",
            b"_prefix\xff",
            b"_classax",
            b"_classcx",
        ] {
            assert_eq!(
                indexed.matches(candidate),
                patterns.iter().any(|p| p.matches(candidate)),
                "size {size}, {candidate:?}"
            );
        }
    }
}

#[test]
fn many_wildcards_match_as_each_one_in_turn_would() {
    // Pieces that share prefixes, repeat within a name and sit beside every
    // kind of wildcard, so that runs overlap, tie and recur.
    let pieces = ["_ZN", "abab", "ab", "foo", "x", "*", "?", "[ab]", "[!f]", "\\*", "\\a", "[", "**", "ZN3foo"];
    let mut state = 1u64;
    let mut pick = |limit: usize| {
        state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        (state >> 33) as usize % limit
    };
    let mut patterns = Vec::new();
    while patterns.len() < 400 {
        let text: String = (0..1 + pick(5)).map(|_| pieces[pick(pieces.len())]).collect();
        patterns.push(BytePattern::from(text));
    }
    let literal = ["_ZN", "abab", "ab", "foo", "x", "*", "a", "3", "[", "\\", "ZN3foo"];
    let names: Vec<String> =
        (0..3000).map(|_| (0..pick(6)).map(|_| literal[pick(literal.len())]).collect::<String>()).collect();
    let mut matched = [0; 2];
    for patterns in [&patterns[..], &patterns[..60], &patterns[100..133], &patterns[200..240]] {
        // Without the patterns that match nearly anything, too.
        let narrow: Vec<BytePattern> =
            patterns.iter().filter(|p| p.bytes().filter(u8::is_ascii_alphanumeric).count() > 5).cloned().collect();
        for patterns in [patterns, &narrow] {
            let indexed = PatternSet::new(patterns);
            for name in &names {
                let expected = patterns.iter().any(|p| p.matches(name.as_bytes()));
                assert_eq!(indexed.matches(name.as_bytes()), expected, "{name}");
                matched[usize::from(expected)] += 1;
            }
        }
    }
    assert!(matched.iter().all(|&count| count > 1000), "{matched:?}");
}

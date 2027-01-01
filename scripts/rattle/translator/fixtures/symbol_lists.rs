//! Inspect every pair of byte range endpoints, including the bytes
//! that themselves have special meaning in bracket expressions. Retain
//! each match bit in order so mistakes cannot cancel each other out.
use bald_symbol_pattern::{
    Pattern,
    bytes::{BytePattern, PatternSet, trim_list_space},
    character_class_len, matches_glob, matches_glob_bytes, matches_wildcard_bytes,
    text::{Name, Text},
};

fn diagnostic(error: &str) -> u16 {
    match error {
        "invalid glob pattern: trailing backslash" => 0x100,
        "invalid glob pattern: unmatched '['" => 0x200,
        "invalid glob pattern: reversed character range" => 0x300,
        _ => panic!("unexpected class error {error}"),
    }
}

fn mask(parsed: Result<Pattern, &'static str>, names: &[u8; 8]) -> u16 {
    match parsed {
        Ok(p) => {
            let mut bits = 0;
            for (index, &name) in names.iter().enumerate() {
                if p.matches(&[name]) {
                    bits |= 1 << index;
                }
            }
            bits
        }
        Err(error) => diagnostic(error),
    }
}

fn classes(first: u8) -> usize {
    let mut results = Vec::new();
    let mut reversed = 0;
    for last in 0..=255u8 {
        let expr = [b'[', first, b'-', last, b']'];
        let names = [0, 127, 128, 255, first, last, first.wrapping_sub(1), last.wrapping_add(1)];
        let len = match bald_llvm_glob::class_len(&expr) {
            Ok(value) => value.unwrap_or(0) as u16,
            Err(error) => diagnostic(error),
        };
        results.push(len);
        results.push(character_class_len(&expr).unwrap_or(0) as u16);
        let gnu = mask(Pattern::parse_bytes(&expr, false), &names);
        let llvm = mask(Pattern::parse_bytes(&expr, true), &names);
        assert!(gnu <= 255);
        if llvm > 255 {
            assert_eq!(llvm, 0x300);
            reversed += 1;
        }
        results.push(gnu);
        results.push(llvm);
        for lld in [false, true] {
            let section = mask(Pattern::parse_section_bytes(&expr, lld), &names);
            if !expr.contains(&b'\\') {
                assert_eq!(section, if lld { llvm } else { gnu });
            }
            results.push(section);
        }
        let normalized = bald_llvm_glob::normalize(&expr);
        match BytePattern::parse(expr.to_vec()) {
            Ok(policy) => {
                let expanded = normalized.unwrap();
                assert_eq!(policy.as_bytes(), expanded.as_deref().unwrap_or(&expr));
                assert_eq!(policy.bytes().collect::<Vec<_>>(), policy.as_bytes());
                let mut bits = 0;
                for (i, &name) in names.iter().enumerate() {
                    if policy.matches(&[name]) {
                        bits |= 1 << i;
                    }
                }
                assert_eq!(llvm, bits);
            }
            Err(error) => {
                assert_eq!(Some(error), normalized.err());
                assert_eq!(llvm, diagnostic(error));
            }
        }
    }
    println!("ranges {first} {results:?}");
    reversed
}

fn spelling(byte: u8) {
    let word = [byte, 0, b'x', byte];
    let text = Text::from(&word);
    let address = text.as_ptr();
    let copied = text.clone();
    assert_ne!(address, copied.as_ptr());
    let returned = text.into_vec();
    assert_eq!(returned.as_ptr(), address);
    assert_eq!(copied.as_slice(), &word);
    let name = Name::from_ascii(copied.clone());
    assert_eq!(name.is_some(), byte < 128);
    if let Some(ref name) = name {
        let s = std::str::from_utf8(&word).unwrap();
        assert_eq!(name.as_str(), s);
        assert!(copied == s);
        assert_eq!(name.clone().into_bytes(), word);
        assert_eq!(Name::from(s.to_owned()), *name);
        assert_eq!(BytePattern::from(s), BytePattern::from(s.to_owned()));
    }
    let padded = [byte, b'x', byte];
    let middle = trim_list_space(&padded);
    let ws = matches!(byte, 9..=13 | 32);
    let expected = if ws { &padded[1..2] } else { &padded[..] };
    assert_eq!(middle, expected);
    assert_eq!(middle.as_ptr(), expected.as_ptr());
    let exact = Pattern::exact_bytes(&word);
    let policy = BytePattern::new(word.to_vec());
    assert_eq!(exact.expression_bytes().as_ref(), &word);
    let shown = String::from_utf8_lossy(&word);
    assert_eq!(exact.expression().as_ref(), shown.as_ref());
    assert_eq!(policy.to_string(), shown);
    println!("text {byte} {copied:?} {name:?} {middle:?} {policy:?} {shown:?}");
}

fn lists(size: usize, globs: bool) {
    let mut selected = Vec::new();
    for i in 0..size {
        let pattern = match i {
            0 if globs => BytePattern::parse(b"symbol_[0-9]".to_vec()).unwrap(),
            1 if globs => BytePattern::parse(b"raw*\xff".to_vec()).unwrap(),
            2 if globs => BytePattern::parse(b"p\\*?".to_vec()).unwrap(),
            _ => BytePattern::new(vec![b'x', (i as u8) | 128, (i as u8) >> 7]),
        };
        selected.push(pattern);
    }
    let set = PatternSet::new(&selected);
    let mut found = Vec::new();
    for b in 0..=255u8 {
        let mut flags = 0u16;
        for (bit, prefix) in [b"x".as_slice(), b"symbol_", b"raw", b"p*", b""].iter().enumerate() {
            let mut name = prefix.to_vec();
            if bit == 0 {
                name.push(b | 128);
                name.push(b >> 7);
            } else {
                name.push(b);
            }
            let result = set.matches(&name);
            assert_eq!(result, selected.iter().any(|p| p.matches(&name)));
            if bit == 0 {
                assert_eq!(result, usize::from(b) < size && (!globs || b >= 3));
            }
            if result {
                flags |= 1 << bit;
            }
            let expr = [b'*', b'?', b'\\', b];
            let raw = matches_glob_bytes(&expr, &name);
            assert_eq!(raw, matches_wildcard_bytes(&expr, &name));
            if let Ok(s) = std::str::from_utf8(&expr) {
                assert_eq!(raw, matches_glob(s, &name));
            }
            if raw {
                flags |= 1 << (5 + bit);
            }
        }
        found.push(flags);
    }
    println!("list {size} {globs} {found:?}");
}

fn main() {
    let mut reversed = 0;
    for first in 0..=255u8 {
        reversed += classes(first);
        spelling(first);
    }
    assert_eq!(reversed, 32352);
    for size in [0, 1, 7, 8, 9, 16, 64, 128, 255, 256] {
        for globs in [false, true] {
            lists(size, globs);
        }
    }
}

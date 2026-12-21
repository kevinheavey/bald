use bald_version_script_lex::{Tok, tokenize_bytes_for};

#[test]
fn unquoted_word_runs_are_ascii_or_one_isolated_byte() {
    // The version parser relies on this lexer boundary when decoding ordinary
    // words without repeating UTF-8 validation. Quoted literals stay byte data.
    for lld in [false, true] {
        for byte in 0..=255 {
            for (prefix, suffix) in [
                (b"V { global: prefix".as_slice(), b"suffix; };".as_slice()),
                (b"V { global: [".as_slice(), b"]; };".as_slice()),
                (b"V".as_slice(), b" {};".as_slice()),
            ] {
                let bytes = [prefix, &[byte], suffix].concat();
                if let Ok(tokens) = tokenize_bytes_for(&bytes, lld) {
                    for token in tokens {
                        if let Tok::Word(word) = token {
                            assert!(word.is_ascii() || word.len() == 1, "{bytes:?}: {word:?}");
                        }
                    }
                }
            }
        }
    }
}

/// LLD's bare words take a single `:`: `a:*` is one glob (it matches
/// `a::v`). `global:` and `local:` still open their scopes, also run into a
/// pattern.
#[test]
fn lld_single_colon_stays_in_its_word() {
    let words = |text: &str| {
        tokenize_bytes_for(text.as_bytes(), true)
            .unwrap()
            .into_iter()
            .map(|token| match token {
                Tok::Word(word) => String::from_utf8_lossy(&word).into_owned(),
                Tok::Colon => ":".into(),
                Tok::Semi => ";".into(),
                Tok::LBrace => "{".into(),
                Tok::RBrace => "}".into(),
                Tok::Literal(word) => format!("{word:?}"),
            })
            .collect::<Vec<_>>()
            .join(" ")
    };
    assert_eq!(words("V { global: a:*; ns::f; local:*; };"), "V { global : a:* ; ns::f ; local : * ; } ;");
    assert_eq!(words("V{global:x;};"), "V { global : x ; } ;");
}

use bald_symbol_class::{character_class_len, may_close_class};

#[test]
fn valid_classes_have_a_bracket_that_may_close_them() {
    let mut texts = vec![b"[".to_vec()];
    while let Some(text) = texts.pop() {
        if text.len() < 7 {
            texts.extend(b"[]\\:.-a!".iter().map(|&b| [&text[..], &[b]].concat()));
        }
        assert!(may_close_class(&text) || character_class_len(&text).is_none(), "{text:?}");
    }
}

#[test]
fn inner_brackets_are_named_only_when_well_formed() {
    for (text, length) in [
        ("[[:alpha:]x]y", Some(12)),
        // An unknown name takes the rest of the text.
        ("[[:nope:]x]y", Some(12)),
        // No names: an ordinary `[`.
        ("[[:Alpha:]x]y", Some(10)),
        ("[[:alpha]x:]y", Some(9)),
        ("[[:a]", Some(5)),
        ("[[.a.]]y", Some(7)),
        ("[[=]=]]y", Some(7)),
        ("[[=]", Some(4)),
        ("[[:z:]]y", Some(6)),
        ("[a-[=]=]y", Some(6)),
        ("[[.ab.]]y", None),
        ("[a-", None),
        ("[[..]a]y", None),
        ("[[.a]", None),
        ("[\\]", None),
        ("[]", None),
        ("[]]y", Some(3)),
    ] {
        assert_eq!(character_class_len(text.as_bytes()), length, "{text}");
    }
}

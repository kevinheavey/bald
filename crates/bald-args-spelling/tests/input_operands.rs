#![cfg(kani)]

use bald_args_spelling::JoinedValues;

#[kani::proof]
#[kani::unwind(30)]
fn joined_operand_is_returned_once_before_any_following_input() {
    fn check(token: &str, key: &str, suffix: &str, next: &str) {
        let mut tail = [next, "last.o"].into_iter();
        let mut words = JoinedValues::new(&mut tail, false);
        assert_eq!(words.split(token), key);
        let operand = words.next().unwrap();
        assert!(std::ptr::eq(operand, &token[key.len() + 1..]));
        assert_eq!(operand, suffix);
        assert!(std::ptr::eq(words.next().unwrap(), next));
        assert_eq!(words.next(), Some("last.o"));
        assert!(words.next().is_none());
    }
    // The following raw argument can itself be a mode, a terminator or an
    // empty argument. It must survive consuming the joined operand.
    let next = ["--", "-Bstatic", ""][(kani::any::<u8>() % 3) as usize];
    match kani::any::<u8>() % 3 {
        0 => check("--library=", "--library", "", next),
        1 => check("--library-path=--", "--library-path", "--", next),
        _ => check("--output=a=λ", "--output", "a=λ", next),
    }
}

#[kani::proof]
#[kani::unwind(8)]
fn gnu_optional_operands_resolve_numeric_looking_words() {
    use bald_args_spelling::scan::{g_operand, thread_count_operand};
    let last = kani::any::<u8>() & 0x7f;
    let decimal = last.is_ascii_digit();
    let octal = (b'0'..=b'7').contains(&last);
    let hex = decimal || (b'a'..=b'f').contains(&last) || (b'A'..=b'F').contains(&last);
    let bytes = [b'0', b'x', last];
    let pair = [b'0', last];
    let word = match kani::any::<u8>() % 3 {
        0 => (&bytes[2..], decimal, decimal),
        1 => (&pair[..], octal, decimal),
        _ => (&bytes[..], hex, hex),
    };
    let text = std::str::from_utf8(word.0).unwrap();
    assert_eq!(g_operand(text), word.1);
    assert_eq!(thread_count_operand(text), word.2);
    kani::cover!(text == "08" && !word.1 && word.2);
}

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
    fn check<const N: usize>(bytes: [u8; N], small_data: bool, threads: bool) {
        let text = std::str::from_utf8(&bytes).unwrap();
        for (claimed, expected) in [
            (bald_args_spelling::scan::g_operand(text), small_data),
            (bald_args_spelling::scan::thread_count_operand(text), threads),
        ] {
            assert_eq!(claimed.is_some(), expected);
            if let Some(word) = claimed {
                assert!(std::ptr::eq(word, text));
            }
        }
    }
    let last = kani::any::<u8>() & 0x7f;
    let decimal = last.is_ascii_digit();
    let hex = decimal || (b'a'..=b'f').contains(&last) || (b'A'..=b'F').contains(&last);
    match kani::any::<u8>() % 3 {
        0 => check([last], decimal, decimal),
        1 => check([b'0', last], true, decimal),
        _ => check([b'0', b'x', last], true, hex),
    }
}

#[kani::proof]
#[kani::unwind(12)]
fn a_declined_operand_is_replayed_once_and_an_accepted_result_consumes_only_its_word() {
    let storage = [b'-', b'-'];
    let terminator = std::str::from_utf8(&storage).unwrap();
    let raw = [terminator, "--fatal-warnings"];
    let len: usize = kani::any();
    kani::assume(len <= raw.len());
    let mut tail = raw[..len].iter().copied();
    let mut words = JoinedValues::new(&mut tail, false);
    let joined: bool = kani::any();
    let token = "--output=--";
    if joined {
        assert_eq!(words.split(token), "--output");
    }
    let expected = if joined { Some(&token["--output=".len()..]) } else { raw[..len].first().copied() };
    let disposition: Option<Result<u8, u8>> = kani::any();
    let mut called = false;
    let result = words.next_if_map(|word| {
        called = true;
        assert!(std::ptr::eq(word, expected.unwrap()));
        disposition
    });
    assert_eq!(called, expected.is_some());
    assert_eq!(result, expected.and(disposition));

    if let Some(expected) = expected
        && disposition.is_none()
    {
        assert!(words.next_if_map(|_| None::<()>).is_none());
        assert!(std::ptr::eq(words.next().unwrap(), expected));
    }
    let consumed_raw = usize::from(!joined && len != 0);
    for remaining in &raw[consumed_raw..len] {
        assert!(std::ptr::eq(words.next().unwrap(), *remaining));
    }
    assert!(words.next().is_none());
    kani::cover!(joined && len == 2 && disposition.is_none());
    kani::cover!(!joined && len == 2 && matches!(disposition, Some(Err(_))));
    kani::cover!(!joined && len == 0);
}

#[kani::proof]
#[kani::unwind(8)]
fn an_invalid_octal_g_size_is_owned_and_cannot_become_a_positional_file() {
    let file = "file.o";
    let mut rest = ["08", file].into_iter();
    let mut cursor = JoinedValues::new(&mut rest, false);
    let claimed = cursor.next_if_map(bald_args_spelling::scan::g_operand);
    assert!(claimed.is_some());
    assert_eq!(claimed.unwrap().as_bytes(), b"08");
    assert!(std::ptr::eq(cursor.next().unwrap(), file));
}

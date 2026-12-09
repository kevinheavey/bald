#![cfg(kani)]

use bald_input_selection::wasm::BinaryProbeScope;

// The expected role and word consumption of each native format spelling are
// specified independently of the parser. None leaves the current scope alone.
fn change() -> (&'static str, Option<&'static str>, Option<bool>) {
    match kani::any::<u8>() {
        0 => ("-b", Some("binary"), Some(true)),
        1 => ("--format", Some("binary"), Some(true)),
        2 => ("-format=binary", None, Some(true)),
        3 => ("--format=binary", None, Some(true)),
        4 => ("-bbinary", None, Some(true)),
        5 => ("-format", Some("elf"), Some(false)),
        6 => ("-bdefault", None, Some(false)),
        7 => ("-belf", None, Some(false)),
        8 => ("--format=default", None, Some(false)),
        9 => ("-b", None, None),
        _ => ("--other", None, None),
    }
}

#[kani::proof]
#[kani::unwind(18)]
fn fallback_keeps_only_inputs_outside_binary_scopes() {
    let mut scope = BinaryProbeScope::default();
    let mut files = Vec::with_capacity(4);
    files.push(0u8);
    let mut raw = false;
    let mut expected = [0u8; 4];
    let mut length = 1;
    for index in 1..=3 {
        let (word, operand, update) = change();
        let separate = matches!(word, "-b" | "--format" | "-format");
        let sentinel = if separate && operand.is_none() { None } else { Some("unconsumed") };
        let mut rest = operand.into_iter().chain(sentinel);
        scope.rejected_option(word, &mut rest, &mut files);
        assert_eq!(rest.next(), sentinel);
        assert!(rest.next().is_none());
        raw = update.unwrap_or(raw);
        files.push(index);
        if !raw {
            expected[length] = index;
            length += 1;
        }
    }
    scope.finish(&mut files);
    assert_eq!(files.len(), length);
    let index = usize::from(kani::any::<u8>() & 3);
    assert_eq!(files.get(index), expected[..length].get(index));
    kani::cover!(files.len() == 1);
    kani::cover!(files.len() == 4);
    kani::cover!(files.as_slice() == [0, 2]);
}

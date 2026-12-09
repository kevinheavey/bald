use super::BinaryProbeScope;

// Unit elements let a real Vec represent every usize length without allocating.
#[kani::proof]
#[kani::unwind(21)]
fn one_step_preserves_the_binary_scope_prefix_invariant() {
    let length: usize = kani::any();
    let retained: usize = kani::any();
    kani::assume(retained <= length);
    let raw: bool = kani::any();
    kani::assume(raw || retained == length);
    let mut scope = BinaryProbeScope { start: raw.then_some(retained) };
    let mut files = vec![(); length];

    // Specify the next event independently of the implementation. While raw is
    // active, files[retained..] is pending. Otherwise every entry is retained.
    let event: u8 = kani::any();
    let (next_length, next_start) = match event {
        0 => {
            kani::assume(length < usize::MAX);
            files.push(());
            (length + 1, raw.then_some(retained))
        }
        1 => {
            scope.finish(&mut files);
            (retained, None)
        }
        _ => {
            let head_bytes: [u8; 16] = kani::any();
            let value_bytes: [u8; 7] = kani::any();
            let word = head_bytes.utf8_chunks().next().unwrap().valid();
            let value = kani::any::<bool>().then(|| value_bytes.utf8_chunks().next().unwrap().valid());
            let (consumes, new_mode) = match word.as_bytes() {
                b"-b" | b"--format" | b"-format" => (value.is_some(), value.map(|v| v.as_bytes() == b"binary")),
                b"-bbinary" | b"--format=binary" | b"-format=binary" => (false, Some(true)),
                b"-belf"
                | b"-bdefault"
                | [b'-', b'f', b'o', b'r', b'm', b'a', b't', b'=', ..]
                | [b'-', b'-', b'f', b'o', b'r', b'm', b'a', b't', b'=', ..] => (false, Some(false)),
                _ => (false, None),
            };
            let mut rest = value.into_iter();
            scope.rejected_option(word, &mut rest, &mut files);
            assert_eq!(rest.len(), usize::from(value.is_some() && !consumes));
            kani::cover!(length == usize::MAX && !raw && new_mode == Some(true));
            kani::cover!(raw && retained < length && new_mode == Some(true));
            kani::cover!(consumes && new_mode == Some(false));
            kani::cover!(value.is_some() && new_mode.is_none());
            match new_mode {
                Some(mode) => (retained, mode.then_some(retained)),
                None => (length, raw.then_some(retained)),
            }
        }
    };
    assert_eq!(files.len(), next_length);
    assert_eq!(scope.start, next_start);
    assert!(scope.start.is_none_or(|prefix| prefix <= files.len()));
    assert!(BinaryProbeScope::default().start.is_none());
    kani::cover!(length == usize::MAX && retained == 0 && raw && event == 1);
    kani::cover!(length == usize::MAX - 1 && raw && retained < length && event == 0);
}

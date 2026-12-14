use super::{NativeOption, classify_option};

// The driver validator is modeled by its answer. All byte strings up to
// twelve bytes are admitted, including ones the transport would not forward.
#[kani::proof]
#[kani::unwind(14)]
fn native_option_distinguishes_names_values_and_library_paths() {
    let bytes: [u8; 12] = kani::any();
    let n: usize = kani::any();
    kani::assume(n <= bytes.len());
    let word = &bytes[..n];
    let (macho, accepts): (bool, bool) = kani::any();
    let mut consulted = false;
    let actual = classify_option(word, macho, || {
        consulted = true;
        accepts
    });

    let directory = !macho && n >= 3 && bytes[0] == b'-' && bytes[1] == b'L';
    // Record the leftmost non-dash by scanning from the other end.
    let mut first = None;
    for &byte in word.iter().rev() {
        if byte != 45 {
            first = Some(byte);
        }
    }
    let has_name = matches!(first, Some(0..=127));
    let unsupported = !directory && has_name && accepts;
    assert!(matches!(actual, NativeOption::UnsupportedValue) == unsupported);
    assert!(matches!(actual, NativeOption::Unknown) == (!directory && !unsupported));
    assert!(consulted == (!directory && has_name));
    if let NativeOption::LibraryDirectory(dir) = actual {
        assert!(directory && dir.len() == n - 2);
        assert!(dir.as_ptr() == word[2..].as_ptr());
    }
    kani::cover!(directory && bytes[2] == 255, "native library directory");
    kani::cover!(
        macho && n == 3 && bytes[0] == 45 && bytes[1] == 76 && bytes[2] == 255 && unsupported,
        "Mach-O -L value"
    );
    kani::cover!(
        n >= 3 && bytes[0] == 45 && bytes[1] == 45 && bytes[2] == 255 && accepts,
        "permissive validator cannot turn a non-UTF-8 name into a value"
    );
    kani::cover!(
        unsupported && n == 4 && bytes[0] == 45 && bytes[2] == b'=' && bytes[3] == 255,
        "recognized option with an invalid value"
    );
    kani::cover!(has_name && consulted && !accepts, "unrecognized spelling");
    kani::cover!(n == 12 && first.is_none(), "no name after all dashes");
    kani::cover!(
        n == 12 && bytes[..10] == *b"----------" && unsupported && bytes[11] == 255,
        "accepted spelling after ten dashes with an invalid value"
    );
}

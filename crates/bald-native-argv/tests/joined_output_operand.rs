#![cfg(all(kani, unix))]

use bald_native_argv::{HEADER, Parse};
use std::os::unix::ffi::OsStrExt;

#[kani::proof]
#[kani::unwind(35)]
fn joined_output_filename_identity_depends_on_which_word_the_parser_claims() {
    match (kani::any(), kani::any()) {
        (true, true) => check::<true, true>(),
        (true, false) => check::<true, false>(),
        (false, true) => check::<false, true>(),
        (false, false) => check::<false, false>(),
    }
}

fn check<const COFF: bool, const WHOLE: bool>() {
    let (word, prefix, full): (&str, &str, &[u8]) = if COFF {
        ("-OuT:--bald-internal-native-file=ff", "-OuT:", b"-OuT:\xff")
    } else {
        ("--output=--bald-internal-native-file=ff", "--output=", b"--output=\xff")
    };
    let mut words = vec![HEADER, word];
    let mut parser = Parse::prepare(&mut words);
    // A preceding -o can claim this entire word. At the head of a group the
    // joined option's own output handler receives just the suffix.
    let value = if WHOLE { words[0] } else { &words[0][prefix.len()..] };
    let output = parser.output(value).unwrap();
    assert!(parser.finish().is_ok(), "claim the native word exactly once");
    assert!(output.as_os_str().as_bytes() == if WHOLE { full } else { &[0xff] });
    kani::cover!(true);
}

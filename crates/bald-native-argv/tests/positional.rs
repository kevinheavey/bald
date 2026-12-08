#![cfg(all(kani, unix))]
#![feature(ascii_char)]

use bald_native_argv::{HEADER, Parse};
use std::os::unix::ffi::OsStrExt;

#[kani::proof]
#[kani::unwind(35)]
fn positional_decoder_preserves_all_two_byte_paths_and_rejects_nul() {
    // ASCII storage keeps the token valid UTF-8 while the four hex digits vary.
    const HEX: &[std::ascii::Char; 16] = b"0123456789abcdef".as_ascii().unwrap();
    let raw: [u8; 2] = kani::any();
    let mut token = const { *b"--bald-internal-native-file=0000".as_ascii().unwrap() };
    for (nibbles, byte) in token.last_chunk_mut::<4>().unwrap().chunks_exact_mut(2).zip(raw) {
        nibbles[0] = HEX[usize::from(byte >> 4)];
        nibbles[1] = HEX[usize::from(byte & 15)];
    }
    let mut argv = vec![HEADER, token.as_str()];
    let mut native = Parse::prepare(&mut argv);
    let mut paths = native.positional_paths(argv.iter().copied());
    let decoded = paths.next().unwrap();
    assert!(paths.next().is_none());
    drop(paths);
    let valid = !raw.contains(&0);
    assert_eq!(native.finish().is_ok(), valid);
    assert_eq!(decoded.is_ok(), valid);
    if let Ok(path) = decoded {
        assert_eq!(path.as_os_str().as_bytes(), raw);
    }
    kani::cover!(raw == [b'-', 0xff]);
    kani::cover!(raw == [0, 0x80]);
}

#[kani::proof]
#[kani::unwind(35)]
fn positional_paths_account_for_exactly_the_native_arguments() {
    let mut argv = vec![
        HEADER,
        "--bald-internal-literal-file=--bald-internal-native-file=2dff",
        "--bald-internal-native-file=2dff",
        "--no-whole-archive",
        "--bald-internal-native-file=2d80",
    ];
    let mut native = Parse::prepare(&mut argv);
    // A skipped native path must still be outstanding even when the parser
    // consumed a literal input with exactly the same spelling.
    let read: [bool; 4] = kani::any();
    let expected: [&[u8]; 4] = [b"--bald-internal-native-file=2dff", b"-\xff", b"--no-whole-archive", b"-\x80"];
    for (i, &token) in argv.iter().enumerate() {
        if read[i] {
            let path = native.positional_paths(std::iter::once(token)).next().unwrap().unwrap();
            assert_eq!(path.as_os_str().as_bytes(), expected[i]);
        }
    }
    assert_eq!(native.finish().is_ok(), read[1] && read[3]);
    kani::cover!(read == [true, false, true, true]);
    kani::cover!(read == [false, true, false, true]);
}

#![cfg(all(kani, unix))]

use bald_native_argv::{HEADER, Parse};
use std::os::unix::ffi::OsStrExt;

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

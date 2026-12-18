#![cfg(unix)]

use std::ffi::OsStr;
use std::os::unix::ffi::OsStrExt;
use std::path::Path;

#[test]
fn native_path_bytes_and_punctuation_survive() {
    for (input, expected) in [(b"\xff/.obj".as_slice(), b"\xff/.exe".as_slice()), (b"a.b/\xfe", b"a.b/\xfe.exe")] {
        let path = bald_args_pe::coff_output_with_extension(Path::new(OsStr::from_bytes(input)), "exe");
        assert_eq!(path.as_os_str().as_bytes(), expected);
    }
}

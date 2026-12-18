#![cfg(unix)]

use std::ffi::OsStr;
use std::os::unix::ffi::OsStrExt;
use std::path::Path;

#[test]
fn native_path_bytes_and_punctuation_survive() {
    let output = Path::new(OsStr::from_bytes(b"out\xfe"));
    for (input, expected) in
        [(b"\xff%/%".as_slice(), b"\xffout\xfe/%".as_slice()), (b"\xff%", b"\xffout\xfe.map"), (b"x\xff", b"x\xff")]
    {
        let path = bald_args_gnu_defaults::map_path(Path::new(OsStr::from_bytes(input)), output);
        assert_eq!(path.as_os_str().as_bytes(), expected);
    }
}

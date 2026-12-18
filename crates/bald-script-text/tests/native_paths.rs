#![cfg(unix)]

use std::ffi::OsStr;
use std::os::unix::ffi::OsStrExt;
use std::path::Path;

#[test]
fn native_path_bytes_and_punctuation_survive() {
    let script = Path::new(OsStr::from_bytes(b"/\xff/./dir/file.ld"));
    assert_eq!(bald_script_text::script_parent(script).as_os_str().as_bytes(), b"/\xff/./dir");
    for prefix in ["=", "$SYSROOT", "${SYSROOT}"] {
        let bytes = [prefix.as_bytes(), b"//\xfe/file"].concat();
        let tail = bald_script_text::sysroot_rest(Path::new(OsStr::from_bytes(&bytes))).unwrap();
        assert_eq!(tail.as_os_str().as_bytes(), b"//\xfe/file");
    }
}

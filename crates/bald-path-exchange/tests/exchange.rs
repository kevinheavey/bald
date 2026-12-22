#![cfg(any(target_os = "linux", target_os = "macos"))]
use bald_path_exchange::exchange;
use std::fs;
use std::os::unix::ffi::OsStrExt as _;

#[test]
fn swaps_existing_entries_and_preserves_them_on_error() {
    let dir = tempfile::tempdir().unwrap();
    let name = |bytes: &[u8]| dir.path().join(std::ffi::OsStr::from_bytes(bytes));
    // APFS only takes UTF-8 names.
    let a = name(if cfg!(target_os = "macos") { "a-é".as_bytes() } else { b"a-\xff" });
    let b = name(b"b");
    fs::write(&a, b"first").unwrap();
    fs::write(&b, b"second").unwrap();
    exchange(&a, &b).unwrap();
    assert_eq!(fs::read(&a).unwrap(), b"second");
    assert_eq!(fs::read(&b).unwrap(), b"first");
    assert_eq!(exchange(&a, &name(b"missing")).unwrap_err().kind(), std::io::ErrorKind::NotFound);
    assert!(exchange(&a, &name(b"b\0ignored")).is_err());
    assert_eq!(fs::read(a).unwrap(), b"second");
    assert_eq!(fs::read(b).unwrap(), b"first");
}

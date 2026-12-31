use bald_chroot::{prescan, rebase, resolve};
use std::borrow::Cow;
use std::ffi::OsStr;
use std::io::Write;
use std::os::unix::ffi::OsStrExt as _;
use std::path::Path;

fn main() {
    assert_eq!(prescan(["-chroot=a", "--chroot", "/b"]), Some(Path::new("/b").to_path_buf()));
    assert_eq!(prescan(["--chroot=a", "--chroot="]), None);
    assert_eq!(prescan(["--chroot", "base", "--", "--chroot=other"]), Some(Path::new("base").to_path_buf()));
    assert_eq!(prescan(["--chroot"]), None);

    let file = std::env::args().nth(1).unwrap();
    let input = std::fs::read(file.as_str()).unwrap();
    let mut bytes = input.as_slice();
    let mut output = Vec::new();
    while !bytes.is_empty() {
        let n = u32::from_le_bytes(bytes[..4].try_into().unwrap()) as usize;
        let path = Path::new(OsStr::from_bytes(&bytes[4..4 + n]));
        bytes = &bytes[4 + n..];
        for base in [None, Some(Path::new("/sys-root")), Some(Path::new("../..")), Some(Path::new(""))] {
            let result = resolve(base, path);
            let owned = matches!(&result, Cow::Owned(_));
            let mut rebased = path.to_path_buf();
            rebase(base, &mut rebased);
            let actual = rebased.as_os_str().as_encoded_bytes();
            assert_eq!(actual, result.as_os_str().as_encoded_bytes());
            assert_eq!(owned, base.is_some() && path.has_root());
            output.push(owned as u8);
            output.extend_from_slice(&(actual.len() as u32).to_le_bytes());
            output.extend_from_slice(actual);
        }
    }
    std::io::stdout().write_all(&output).unwrap();
}

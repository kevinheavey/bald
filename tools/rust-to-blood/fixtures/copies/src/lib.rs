//! Copies of files, what is written to them at a place, their kinds, and output.
#![cfg(test)]

use std::fs;
use std::io::{ErrorKind, Write};
use std::os::unix::fs::{FileExt, FileTypeExt, MetadataExt, PermissionsExt, symlink};

#[test]
fn copied() {
    let dir = tempfile::tempdir().unwrap();
    let (a, b) = (dir.path().join("a"), dir.path().join("b"));
    fs::write(&a, "contents").unwrap();
    fs::set_permissions(&a, fs::Permissions::from_mode(0o640)).unwrap();
    assert_eq!(fs::copy(&a, &b).unwrap(), 8);
    assert_eq!(fs::read(&b).unwrap(), b"contents");
    assert_eq!(fs::metadata(&b).unwrap().mode() & 0o7777, 0o640);
    // The file that is there stays the same file, and gets the mode.
    let c = dir.path().join("c");
    fs::write(&c, "something longer").unwrap();
    let before = fs::metadata(&c).unwrap().ino();
    let link = dir.path().join("link");
    symlink(&a, &link).unwrap();
    assert_eq!(fs::copy(&link, &c).unwrap(), 8);
    assert_eq!((fs::read(&c).unwrap().len(), fs::metadata(&c).unwrap().ino()), (8, before));
    assert_eq!(fs::metadata(&c).unwrap().mode() & 0o7777, 0o640);
    assert_eq!(fs::copy(dir.path().join("none"), &c).unwrap_err().kind(), ErrorKind::NotFound);
    assert_eq!(fs::read(&c).unwrap(), b"contents");
    assert_eq!(fs::copy(&c, &c).unwrap(), 0);
    assert!(fs::read(&c).unwrap().is_empty());
    let error = fs::copy(dir.path(), &c).unwrap_err();
    assert_eq!(error.kind(), ErrorKind::InvalidInput);
    assert_eq!(error.to_string(), "the source path is neither a regular file nor a symlink to a regular file");
}

#[test]
fn directories() {
    let dir = tempfile::tempdir().unwrap();
    let (a, file) = (dir.path().join("a"), dir.path().join("file"));
    fs::create_dir(&a).unwrap();
    fs::write(a.join("x"), "").unwrap();
    fs::write(&file, "").unwrap();
    assert_eq!(fs::remove_dir(&a).unwrap_err().kind(), ErrorKind::DirectoryNotEmpty);
    fs::remove_file(a.join("x")).unwrap();
    fs::remove_dir(&a).unwrap();
    assert!(!a.exists());
    assert_eq!(fs::remove_dir(&a).unwrap_err().kind(), ErrorKind::NotFound);
    assert_eq!(fs::remove_dir(&file).unwrap_err().kind(), ErrorKind::NotADirectory);
    assert!(file.exists());
}

#[test]
fn at_a_place() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("a");
    fs::write(&path, "0123456789").unwrap();
    let file = fs::OpenOptions::new().write(true).open(&path).unwrap();
    let bytes = b"abc";
    assert_eq!(file.write_at(bytes, 2).unwrap(), 3);
    assert_eq!(file.write_at(&bytes[..1], 11).unwrap(), 1);
    assert_eq!(fs::read(&path).unwrap(), b"01abc56789\0a");
    assert!(fs::File::open(&path).unwrap().write_at(bytes, 0).is_err());
}

#[test]
fn kinds() {
    let dir = tempfile::tempdir().unwrap();
    let kind = |path: &std::path::Path| fs::metadata(path).is_ok_and(|m| m.file_type().is_fifo());
    assert!(!kind(dir.path()));
    let null = fs::metadata("/dev/null").unwrap();
    assert!(null.file_type().is_char_device() && !null.file_type().is_fifo());
    assert!(!null.file_type().is_block_device() && !FileTypeExt::is_socket(&null.file_type()));
}

#[test]
fn output() {
    let mut out = std::io::stdout().lock();
    writeln!(out, "a line of {}", 1).unwrap();
    out.write_all(b"another\n").unwrap();
    out.flush().unwrap();
    let _ = writeln!(std::io::stdout(), "the last");
}

fn checked(n: i32) -> i32 {
    if n < 0 {
        println!("leaving");
        std::process::exit(n);
    }
    n * 2
}

fn must(n: Option<i32>) -> i32 {
    let Some(n) = n else { std::process::exit(3) };
    match n {
        0 => std::process::exit(1),
        n => n,
    }
}

#[test]
fn not_leaving() {
    assert_eq!((checked(4), must(Some(2))), (8, 2));
}

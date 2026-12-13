#![cfg(target_os = "linux")]

use bald_lto_input_fd::module::Module;
use bald_lto_input_fd::{Reopen, claim_fd};
use std::fs::{self, File};
use std::os::fd::{AsRawFd, RawFd};
use std::os::unix::fs::MetadataExt;
use std::path::PathBuf;

fn path(fd: RawFd) -> PathBuf {
    PathBuf::from(format!("/proc/self/fd/{fd}"))
}

fn fixture(name: &str) -> PathBuf {
    std::env::temp_dir().join(format!("bald-{}-{name}", std::process::id()))
}

#[test]
fn display_names_never_select_a_different_module() {
    let name = fixture("lib.a(member.o)");
    fs::write(&name, b"pink").unwrap();
    let fd = claim_fd(name.to_str().unwrap(), b"blue").unwrap();
    assert_eq!(fs::read(path(fd.as_raw_fd())).unwrap(), b"blue");
    let module = Module::direct(&name, b"blue", |_| None);
    assert!(module.path().is_none());
    let (file, source) = module.descriptor(b"blue", true).unwrap();
    assert_eq!(fs::read(path(file.as_raw_fd())).unwrap(), b"blue");
    let mut reopen = Reopen::default();
    reopen.retain(3, source);
    assert!(reopen.open(2, b"blue").unwrap().is_none());
    for _ in 0..2 {
        let fd = reopen.open(3, b"blue").unwrap().unwrap();
        assert_eq!(fs::read(path(fd)).unwrap(), b"blue");
        reopen.release(3);
    }
    fs::remove_file(name).unwrap();
}

#[test]
fn unchanged_files_reuse_the_original_inode_but_replacements_do_not() {
    let name = fixture("standalone.o");
    let bytes = b"blue".as_slice();
    fs::write(&name, bytes).unwrap();
    let module = Module::direct(&name, bytes, |_| None);
    let (file, source) = module.descriptor(bytes, true).unwrap();
    let ino = fs::metadata(&name).unwrap().ino();
    assert_eq!(File::from(file).metadata().unwrap().ino(), ino);
    let mut reopen = Reopen::default();
    reopen.retain(0, source);
    let fd = reopen.open(0, bytes).unwrap().unwrap();
    assert_eq!(fs::metadata(path(fd)).unwrap().ino(), ino);
    reopen.release(0);
    let replacement = name.with_extension("new");
    fs::write(&replacement, b"pink").unwrap();
    fs::rename(replacement, &name).unwrap();
    let fd = reopen.open(0, bytes).unwrap().unwrap();
    assert_eq!(fs::read(path(fd)).unwrap(), bytes);
    fs::remove_file(name).unwrap();
}

#[test]
fn equal_length_rewrite_discards_backing_on_both_reads() {
    let name = fixture("rewritten.o");
    let mut module = Module::memory(b"blue");
    module.stage(&name).unwrap();
    let (file, source) = module.descriptor(b"pink", true).unwrap();
    assert_eq!(fs::read(path(file.as_raw_fd())).unwrap(), b"pink");
    let mut reopen = Reopen::default();
    reopen.retain(0, source);
    let fd = reopen.open(0, b"pink").unwrap().unwrap();
    assert_eq!(fs::read(path(fd)).unwrap(), b"pink");
    fs::remove_file(name).unwrap();
}

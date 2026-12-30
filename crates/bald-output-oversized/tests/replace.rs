#![cfg(unix)]

use bald_output_io::OutputTransaction;
use bald_output_oversized::replace;
use bald_output_prepare::OpenedOutput;
use std::fs;
use std::os::unix::fs::MetadataExt;
use std::path::{Path, PathBuf};

fn prepared(path: &Path) -> (OutputTransaction, PathBuf, OpenedOutput) {
    let transaction = OutputTransaction::default();
    let working = transaction.staging().working_path(path).unwrap();
    fs::write(&working, b"prepared").unwrap();
    let file = fs::File::options().read(true).write(true).open(&working).unwrap();
    transaction.track_staged(path, &working, &file).unwrap();
    let opened = OpenedOutput { file, reused: false, prepared_map: None };
    (transaction, working, opened)
}

#[test]
fn the_old_file_has_no_name_left_for_a_discard_thread_to_remove() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("image");
    let (transaction, working, mut opened) = prepared(&path);
    let old = opened.file.try_clone().unwrap();
    let mut discard = working.clone().into_os_string();
    discard.push("-discard");
    fs::write(&discard, b"unrelated").unwrap();

    assert!(replace(&mut opened, &transaction, &path));
    assert_eq!(fs::read(&discard).unwrap(), b"unrelated");
    assert_eq!(old.metadata().unwrap().nlink(), 0);
    assert_eq!(opened.file.metadata().unwrap().len(), 0);
    assert_eq!(fs::metadata(&working).unwrap().ino(), opened.file.metadata().unwrap().ino());
}

#[test]
fn a_busy_replacement_name_leaves_the_preparation_usable() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("image");
    let (transaction, working, mut opened) = prepared(&path);
    let mut next = working.clone().into_os_string();
    next.push("-fresh");
    fs::write(&next, b"busy").unwrap();

    assert!(!replace(&mut opened, &transaction, &path));
    assert_eq!(fs::read(&next).unwrap(), b"busy");
    assert_eq!(fs::read(&working).unwrap(), b"prepared");
    assert_eq!(fs::metadata(&working).unwrap().ino(), opened.file.metadata().unwrap().ino());
}

#[test]
fn rollback_follows_the_new_working_file() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("image");
    let (transaction, working, mut opened) = prepared(&path);
    fs::write(&path, b"published").unwrap();
    assert!(replace(&mut opened, &transaction, &path));
    transaction.rollback().unwrap();
    assert!(!working.exists());
    assert_eq!(fs::read(&path).unwrap(), b"published");
}

#[test]
fn leave_a_different_file_at_the_working_name_alone() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("image");
    let (transaction, working, mut opened) = prepared(&path);
    fs::remove_file(&working).unwrap();
    fs::write(&working, b"different").unwrap();

    assert!(!replace(&mut opened, &transaction, &path));
    transaction.rollback().unwrap();
    assert_eq!(fs::read(&working).unwrap(), b"different");
    assert_eq!(fs::read_dir(dir.path()).unwrap().count(), 1);
}

#[test]
fn the_handle_must_belong_to_the_staged_output() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("image");
    let (transaction, working, mut opened) = prepared(&path);
    let unrelated = tempfile::tempfile().unwrap();
    unrelated.set_len(123).unwrap();
    opened.file = unrelated;

    assert!(!replace(&mut opened, &transaction, &path));
    assert_eq!(opened.file.metadata().unwrap().len(), 123);
    assert_eq!(fs::read(&working).unwrap(), b"prepared");
    transaction.rollback().unwrap();
    assert_eq!(fs::read_dir(dir.path()).unwrap().count(), 0);
}

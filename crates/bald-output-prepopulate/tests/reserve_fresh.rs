#![cfg(target_os = "linux")]
//! A fresh output left unprepared still has its blocks allocated early, and
//! its open takes that file.

use bald_output_io::{OutputTransaction, open_output};
use bald_output_prepopulate::{prepopulate_supported_on_file_system, reserve_fresh};
use std::fs;

const LEN: usize = 130 << 20;

fn supported(directory: &std::path::Path) -> bool {
    prepopulate_supported_on_file_system(&fs::File::open(directory).unwrap())
}

fn working_files(directory: &std::path::Path) -> Vec<String> {
    let names = fs::read_dir(directory).unwrap().map(|entry| entry.unwrap().file_name().into_string().unwrap());
    names.filter(|name| name.contains(".bald-")).collect()
}

#[test]
fn the_open_takes_the_reserved_file() {
    let directory = tempfile::tempdir().unwrap();
    if !supported(directory.path()) {
        return;
    }
    let path = directory.path().join("out");
    let transaction = OutputTransaction::default();
    reserve_fresh(transaction.staging(), &path, LEN);
    let (file, reused) = open_output(&path, &transaction).unwrap();
    assert!(!reused);
    // A failed allocation (a full disk) leaves an empty file instead.
    let len = file.metadata().unwrap().len();
    assert!(len == LEN as u64 || len == 0, "{len}");
    file.set_len(4096).unwrap();
    drop(file);
    drop(bald_test_support_par::par(|par| transaction.commit(par)).map_err(|failure| failure.error).unwrap());
    assert_eq!(fs::metadata(&path).unwrap().len(), 4096);
    assert!(working_files(directory.path()).is_empty());
}

#[test]
fn an_unopened_reservation_is_removed() {
    let directory = tempfile::tempdir().unwrap();
    if !supported(directory.path()) {
        return;
    }
    let path = directory.path().join("out");
    let transaction = OutputTransaction::default();
    reserve_fresh(transaction.staging(), &path, LEN);
    drop(transaction);
    assert!(working_files(directory.path()).is_empty());
    assert!(!path.exists());
}

#[test]
fn an_existing_output_is_not_reserved() {
    let directory = tempfile::tempdir().unwrap();
    let path = directory.path().join("out");
    fs::write(&path, b"old").unwrap();
    let transaction = OutputTransaction::default();
    reserve_fresh(transaction.staging(), &path, LEN);
    assert!(working_files(directory.path()).is_empty());
}

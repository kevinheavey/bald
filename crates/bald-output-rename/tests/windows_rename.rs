#![cfg(windows)]
use std::os::windows::fs::OpenOptionsExt as _;
use std::time::{Duration, Instant};

/// A scanner that opens a just-written output without delete sharing makes a
/// rename fail with a sharing violation until it closes the file.
#[test]
fn rename_waits_for_a_brief_holder() {
    let directory = tempfile::tempdir().unwrap();
    let working = directory.path().join("working");
    let output = directory.path().join("output");
    std::fs::write(&working, b"linked").unwrap();
    let held = std::fs::OpenOptions::new().read(true).share_mode(1).open(&working).unwrap(); // FILE_SHARE_READ
    assert!(std::fs::rename(&working, &output).is_err(), "the holder must block a plain rename");
    let holder = std::thread::spawn(move || {
        std::thread::sleep(Duration::from_millis(150));
        drop(held);
    });
    bald_output_rename::rename(&working, &output).unwrap();
    holder.join().unwrap();
    assert_eq!(std::fs::read(&output).unwrap(), b"linked");
    assert!(!working.exists());
}

#[test]
fn rename_does_not_retry_other_errors() {
    let directory = tempfile::tempdir().unwrap();
    let start = Instant::now();
    let error = bald_output_rename::rename(&directory.path().join("absent"), &directory.path().join("output"));
    assert_eq!(error.unwrap_err().kind(), std::io::ErrorKind::NotFound);
    assert!(start.elapsed() < Duration::from_millis(500));
}

/// Windows reports a directory destination as access denied, as it does a
/// held file; waiting cannot make it a file.
#[test]
fn rename_onto_a_directory_fails_at_once() {
    let directory = tempfile::tempdir().unwrap();
    let working = directory.path().join("working");
    let output = directory.path().join("output");
    std::fs::write(&working, b"linked").unwrap();
    std::fs::create_dir(&output).unwrap();
    let start = Instant::now();
    assert!(bald_output_rename::rename(&working, &output).is_err());
    assert!(start.elapsed() < Duration::from_millis(500));
}

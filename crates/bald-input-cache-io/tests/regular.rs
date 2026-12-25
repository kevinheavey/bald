#![cfg(unix)]

use bald_input_cache_io::{open_regular, read_regular, write_regular, write_side_record};

#[test]
fn a_fifo_beside_the_cache_is_refused_without_waiting() {
    let dir = std::env::temp_dir().join(format!("bald-cache-io-fifo-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let file = dir.join("file");
    std::fs::write(&file, b"state").unwrap();
    assert_eq!(read_regular(&file).unwrap(), b"state");
    write_regular(&file, b"new").unwrap();
    assert_eq!(read_regular(&file).unwrap(), b"new");
    write_regular(&dir.join("made"), b"made").unwrap();
    assert_eq!(read_regular(&dir.join("made")).unwrap(), b"made");
    assert!(open_regular::<true>(&file).is_ok());
    let fifo = dir.join("fifo");
    let made = std::process::Command::new("mkfifo").arg(&fifo).status().is_ok_and(|status| status.success());
    if made {
        assert!(read_regular(&fifo).is_err());
        assert!(open_regular::<true>(&fifo).is_err());
        assert!(write_regular(&fifo, b"state").is_err());
        // The record goes instead of being out of date.
        let temporary = std::process::Command::new("mkfifo").arg(dir.join("file.tmp")).status().unwrap();
        assert!(temporary.success());
        write_side_record(&file, b"newer".to_vec());
        assert!(!file.exists());
    }
    assert!(read_regular(std::path::Path::new("/dev/null")).is_err());
    std::fs::remove_dir_all(&dir).unwrap();
}

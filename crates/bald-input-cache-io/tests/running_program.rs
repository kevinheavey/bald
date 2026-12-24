//! Windows locks a running program against writes, but a null link must still date it.
#![cfg(windows)]
use bald_input_cache_io::touch_modified;
use std::os::windows::fs::OpenOptionsExt as _;
use std::time::{Duration, SystemTime};

#[test]
fn an_output_that_may_not_be_written_is_still_dated() {
    const FILE_SHARE_READ: u32 = 1;
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("out.exe");
    std::fs::write(&path, b"image").unwrap();
    let old = SystemTime::now() - Duration::from_secs(3600);
    std::fs::File::options().write(true).open(&path).unwrap().set_modified(old).unwrap();

    // As a running program's image: others may read it, but not write it.
    let _held = std::fs::File::options().read(true).share_mode(FILE_SHARE_READ).open(&path).unwrap();
    assert!(std::fs::File::options().write(true).open(&path).is_err());
    touch_modified(&path).unwrap();
    let dated = std::fs::metadata(&path).unwrap().modified().unwrap();
    assert!(dated > old + Duration::from_secs(1800), "{dated:?}");
}

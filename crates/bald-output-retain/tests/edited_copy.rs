#![cfg(unix)]

use bald_output_retain::{restore_side, retain_side};
use std::fs;

#[test]
fn an_edit_that_restores_the_mtime_is_not_intact() {
    let dir = tempfile::tempdir().unwrap();
    let (output, cache) = (dir.path().join("a.pdb"), dir.path().join("a.cache"));
    fs::write(&output, b"the output as linked").unwrap();
    let keep = || {
        bald_test_support_par::par(|par| retain_side(par, &output, &cache, ".kept"));
        fs::remove_file(&output).unwrap();
    };
    let restore = || bald_test_support_par::par(|par| restore_side(par, None, &output, &cache, ".kept"));
    keep();
    assert!(restore());
    keep();
    let kept = bald_input_cache_io::side_file(&cache, ".kept");
    let mtime = fs::metadata(&kept).unwrap().modified().unwrap();
    std::thread::sleep(std::time::Duration::from_millis(20));
    fs::write(&kept, b"the output as edited").unwrap();
    fs::File::options().write(true).open(&kept).unwrap().set_modified(mtime).unwrap();
    assert!(!restore());
}

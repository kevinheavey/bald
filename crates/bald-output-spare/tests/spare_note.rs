//! Naming a spare moves the output's ctime: a relink cache that recorded
//! the output just before accepts exactly that move, and nothing after it.
#![cfg(target_os = "linux")]
use bald_input_cache_io::spare_note::moved_by_spare;
use std::os::unix::fs::MetadataExt as _;
use std::path::Path;

fn recorded(path: &Path) -> [u64; 5] {
    let stat = bald_output_stat::stat_output(path).unwrap();
    let id = stat.identity;
    [id.inode, id.device, id.size, id.mtime_ns, stat.change_ns]
}

#[test]
fn only_the_ctime_the_spare_moved_is_accepted() {
    let directory = tempfile::tempdir().unwrap();
    let (output, cache) = (directory.path().join("out"), directory.path().join("out.bald-cache"));
    let spare = bald_input_cache_io::side_file(&cache, ".output.spare");
    std::fs::write(&output, b"program").unwrap();
    let before = recorded(&output);
    std::thread::sleep(std::time::Duration::from_millis(20));
    bald_output_spare::name(&output, &spare);
    let stat = bald_output_stat::stat_output(&output).unwrap();
    assert_ne!(stat.change_ns, before[4], "the new name moved the ctime");
    assert_eq!(stat.metadata.ino(), std::fs::metadata(&spare).unwrap().ino());
    assert!(moved_by_spare(&cache, before, &stat));
    // A cache that recorded another ctime, as after an edit it missed.
    let mut other = before;
    other[4] -= 1;
    assert!(!moved_by_spare(&cache, other, &stat));
    // An in-place rewrite that puts the mtime back moves the ctime again.
    std::thread::sleep(std::time::Duration::from_millis(20));
    let modified = stat.metadata.modified().unwrap();
    std::fs::write(&output, b"PROGRAM").unwrap();
    std::fs::File::options().write(true).open(&output).unwrap().set_modified(modified).unwrap();
    assert!(!moved_by_spare(&cache, before, &bald_output_stat::stat_output(&output).unwrap()));
}

#[test]
fn a_spare_that_names_the_output_already_leaves_its_ctime() {
    let directory = tempfile::tempdir().unwrap();
    let (output, cache) = (directory.path().join("out"), directory.path().join("out.bald-cache"));
    let spare = bald_input_cache_io::side_file(&cache, ".output.spare");
    std::fs::write(&output, b"program").unwrap();
    bald_output_spare::name(&output, &spare);
    assert!(bald_output_spare::names(&spare, &output));
    // A null link: the cache records the output as the spare left it.
    let before = recorded(&output);
    std::thread::sleep(std::time::Duration::from_millis(20));
    bald_output_spare::name(&output, &spare);
    assert_eq!(recorded(&output), before, "naming the same file again moved the output's ctime");
    // Another file at the output's path is named afresh.
    std::fs::remove_file(&output).unwrap();
    std::fs::write(&output, b"next").unwrap();
    assert!(!bald_output_spare::names(&spare, &output));
    bald_output_spare::name(&output, &spare);
    assert!(bald_output_spare::names(&spare, &output));
}

#[test]
fn dropping_an_old_spare_preserves_the_published_file() {
    let directory = tempfile::tempdir().unwrap();
    let output = directory.path().join("out");
    let spare = directory.path().join("old.spare");
    std::fs::write(&output, b"live").unwrap();
    std::fs::write(&spare, b"old").unwrap();
    let identity = recorded(&output);
    bald_output_spare::drop_name(&spare, &output);
    assert!(!spare.exists());
    assert_eq!(identity, recorded(&output));
    std::fs::hard_link(&output, &spare).unwrap();
    bald_output_spare::drop_name(&spare, &output);
    assert!(bald_output_spare::names(&spare, &output));
}

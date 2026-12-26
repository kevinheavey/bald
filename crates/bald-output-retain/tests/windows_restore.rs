#![cfg(windows)]

use bald_input_cache_io::stat_path;
use bald_output_retain::{path_beside, restore, retain};

#[test]
fn a_replaced_retained_output_cannot_be_restored_by_size_and_mtime() {
    let dir = tempfile::tempdir().unwrap();
    let output = dir.path().join("app.exe");
    let cache = dir.path().join("cache");
    std::fs::write(&output, b"linked bytes").unwrap();
    let (metadata, identity) = stat_path(&output).unwrap();
    bald_test_support_par::par(|par| retain(par, &output, &cache));
    std::fs::remove_file(&output).unwrap();
    assert!(bald_test_support_par::par(|par| restore(par, None, &output, &cache, identity)));
    assert_eq!(stat_path(&output).unwrap().1, identity);
    // Keep the real file alive while replacing the retained pathname, just
    // as a cache-copying tool can do while preserving size and timestamps.
    let kept = path_beside(&cache);
    std::fs::remove_file(&kept).unwrap();
    std::fs::rename(&output, dir.path().join("original.exe")).unwrap();
    std::fs::write(&kept, b"edited bytes").unwrap();
    std::fs::File::options().write(true).open(&kept).unwrap().set_modified(metadata.modified().unwrap()).unwrap();
    let replacement = stat_path(&kept).unwrap().1;
    assert_eq!(replacement.size, identity.size);
    assert_eq!(replacement.mtime_ns, identity.mtime_ns);
    assert_ne!(replacement.inode, identity.inode);
    assert!(!bald_test_support_par::par(|par| restore(par, None, &output, &cache, identity)));
    assert!(!output.exists());
}

/// Retaining the output hard-links it, which moves its change time after
/// the cache recorded it: the next link accepts exactly that move, and an
/// in-place rewrite that puts the last-write time back is still a change.
#[test]
fn retaining_notes_the_change_time_its_hard_link_moves() {
    use bald_input_cache_io::spare_note::moved_by_spare;
    use bald_output_stat::stat_output;
    let dir = tempfile::tempdir().unwrap();
    let output = dir.path().join("app.exe");
    let cache = dir.path().join("cache");
    std::fs::write(&output, b"linked bytes").unwrap();
    let record = |stat: &bald_output_stat::OutputStat| {
        let id = stat.identity;
        [id.inode, id.device, id.size, id.mtime_ns, stat.change_ns]
    };
    let before = stat_output(&output).unwrap();
    assert_ne!(before.change_ns, 0, "Windows reads the handle's change time");
    let recorded = record(&before);
    // Times move a clock tick at a time; wait one out between each step.
    let tick = || std::thread::sleep(std::time::Duration::from_millis(20));
    tick();
    bald_test_support_par::par(|par| retain(par, &output, &cache));
    let after = stat_output(&output).unwrap();
    assert_ne!(after.change_ns, before.change_ns, "the retained hard link moved the change time");
    assert!(moved_by_spare(&cache, recorded, &after));
    // The copy already names the file: retained again, it moves nothing.
    tick();
    bald_test_support_par::par(|par| retain(par, &output, &cache));
    let again = stat_output(&output).unwrap();
    assert_eq!(record(&again), record(&after));
    assert!(moved_by_spare(&cache, recorded, &again));
    // A rewrite of the same size that restores the last-write time.
    let modified = again.metadata.modified().unwrap();
    tick();
    std::fs::write(&output, b"LINKED BYTES").unwrap();
    std::fs::File::options().write(true).open(&output).unwrap().set_modified(modified).unwrap();
    let rewritten = stat_output(&output).unwrap();
    assert_eq!(rewritten.identity, again.identity, "size, mtime and file identity all look unchanged");
    assert!(!moved_by_spare(&cache, recorded, &rewritten));
}

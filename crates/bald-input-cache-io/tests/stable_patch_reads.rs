use bald_input_cache_io::{
    open_loaded_cache, open_stable_patch_candidate, read_stable_patch_candidate, scan_stable_patch_candidate,
    stat_file, touch_modified,
};
use std::fs::{self, File, FileTimes};

#[test]
fn known_size_reads_preserve_bytes_times_and_limits_at_buffer_boundaries() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("input");
    for len in [0, 1, 8191, 8192, 8193, 21160, 65536, 262144] {
        let bytes: Vec<_> = (0..len).map(|i| (i * 37 + 11) as u8).collect();
        fs::write(&path, &bytes).unwrap();
        let before = stat_file(&File::open(&path).unwrap()).unwrap();
        let (read, time) = read_stable_patch_candidate(path.to_str().unwrap(), before, len as u64).unwrap();
        assert_eq!(read, bytes, "len={len}");
        assert_eq!(time.mtime_ns, before.mtime_ns);
        if len != 0 {
            assert!(read_stable_patch_candidate(path.to_str().unwrap(), before, len as u64 - 1).is_none());
        }
    }
}

#[test]
fn known_size_reads_refuse_truncated_and_grown_files() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("input");
    for new_len in [0, 8192, 21159, 21161, 30000] {
        fs::write(&path, vec![1; 21160]).unwrap();
        let before = stat_file(&File::open(&path).unwrap()).unwrap();
        fs::write(&path, vec![2; new_len]).unwrap();
        assert!(read_stable_patch_candidate(path.to_str().unwrap(), before, 21160).is_none(), "new_len={new_len}");
    }
}

#[test]
fn known_size_reads_refuse_same_length_replacement_with_the_old_timestamp() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("input");
    let replacement = dir.path().join("replacement");
    fs::write(&path, vec![1; 21160]).unwrap();
    let file = File::open(&path).unwrap();
    let before = stat_file(&file).unwrap();
    let modified = file.metadata().unwrap().modified().unwrap();
    fs::write(&replacement, vec![2; 21160]).unwrap();
    File::options().write(true).open(&replacement).unwrap().set_times(FileTimes::new().set_modified(modified)).unwrap();
    // Close the original handle before replacement, including on Windows.
    drop(file);
    fs::rename(&replacement, &path).unwrap();
    let after = stat_file(&File::open(&path).unwrap()).unwrap();
    assert_eq!((after.size, after.mtime_ns), (before.size, before.mtime_ns));
    assert!(read_stable_patch_candidate(path.to_str().unwrap(), before, 21160).is_none());
}

#[test]
fn a_scanned_patch_candidate_is_the_whole_file_or_none() {
    let directory = tempfile::tempdir().unwrap();
    let path = directory.path().join("object");
    let bytes: Vec<u8> = (0..10_000u32).map(|i| (i % 251) as u8).collect();
    std::fs::write(&path, &bytes).unwrap();
    let name = path.to_str().unwrap();
    let before = stat_file(&std::fs::File::open(&path).unwrap()).unwrap();
    for piece in [1, 4096, 10_000, 65_536] {
        let (mut storage, mut seen) = (vec![0; piece], Vec::<u8>::new());
        let time = scan_stable_patch_candidate(name, before, &mut storage, |bytes| seen.extend(bytes));
        assert!(time.is_some() && seen == bytes, "{piece}");
    }
    let mut storage = vec![0; 4096];
    for size in [before.size - 1, before.size + 1] {
        let other = bald_input_name::MetadataIdentity { size, ..before };
        assert!(scan_stable_patch_candidate(name, other, &mut storage, |_| {}).is_none());
    }
}

/// The mapped route for large candidates records the same times as the
/// read route: none that a same-size rewrite in the tick could match.
#[test]
fn a_racy_mapped_patch_candidate_records_no_stamp() {
    let path = std::env::temp_dir().join(format!(
        "bald-racy-mapped-candidate-{}-{:?}",
        std::process::id(),
        std::thread::current().id()
    ));
    std::fs::write(&path, b"new").unwrap();
    let name = path.to_str().unwrap();
    let before = stat_file(&std::fs::File::open(&path).unwrap()).unwrap();
    let (_, racy) = open_stable_patch_candidate(name, before).unwrap();
    // A write generation (macOS) moves at every write: nothing is racy there.
    assert!(racy.stamp == 0 || cfg!(target_os = "macos"), "a just-written file is racy");
    std::thread::sleep(std::time::Duration::from_millis(60));
    let (file, settled) = open_stable_patch_candidate(name, before).unwrap();
    assert_eq!(settled, bald_input_generation_note::file_note(&file, &file.metadata().unwrap()));
    let _ = std::fs::remove_file(path);
}

#[test]
fn loaded_cache_opens_only_while_its_path_names_it() {
    let path = std::env::temp_dir().join(format!(
        "bald-loaded-cache-{}-{:?}",
        std::process::id(),
        std::thread::current().id()
    ));
    let replacement = path.with_extension("new");
    std::fs::write(&path, b"cache").unwrap();
    let loaded = stat_file(&std::fs::File::open(&path).unwrap()).unwrap();
    assert!(open_loaded_cache(&path, loaded).is_some());
    // Another link renames its own cache over the path.
    std::fs::write(&replacement, b"other").unwrap();
    std::fs::rename(&replacement, &path).unwrap();
    assert!(open_loaded_cache(&path, loaded).is_none());
    std::fs::remove_file(&path).unwrap();
}

/// A process notes when its one link began, so only one test may link.
#[test]
#[cfg(target_os = "linux")]
fn output_stamps_are_not_ahead_and_show_later_writes() {
    output_stamp_is_between_the_inputs_and_what_is_made_next();
    a_short_links_stamp_shows_an_immediate_overwrite();
}

/// A stamp of the wall clock is up to a tick ahead of the clock Linux gives
/// files: what the build's next step made was then older than its input, and
/// Ninja and Make ran the step again.
#[cfg(target_os = "linux")]
fn output_stamp_is_between_the_inputs_and_what_is_made_next() {
    let dir = tempfile::tempdir().unwrap();
    let modified = |path: &std::path::Path| std::fs::metadata(path).unwrap().modified().unwrap();
    for round in 0..200 {
        let [input, output, next] = ["input", "output", "next"].map(|name| dir.path().join(format!("{name}{round}")));
        std::fs::write(&input, b"input").unwrap();
        bald_input_cache_io::link_begins();
        std::fs::write(&output, b"good").unwrap();
        // Longer than any two ticks (CONFIG_HZ is at least 100).
        std::thread::sleep(std::time::Duration::from_millis(21));
        touch_modified(&output).unwrap();
        std::fs::write(&next, b"next").unwrap();
        let stamped = modified(&output);
        assert!(modified(&input) <= stamped, "round {round}: the output is older than its input");
        assert!(stamped < modified(&next), "round {round}: the output is not older than what follows it");
        std::fs::write(&output, b"bad!").unwrap();
        assert_ne!(modified(&output), stamped, "round {round}: a write after the stamp shows");
    }
}

/// A link shorter than a tick still ends no earlier than its inputs, and a
/// rewrite at once still shows.
#[cfg(target_os = "linux")]
fn a_short_links_stamp_shows_an_immediate_overwrite() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("output");
    for _ in 0..200 {
        let input = dir.path().join("input");
        std::fs::write(&input, b"input").unwrap();
        bald_input_cache_io::link_begins();
        std::fs::write(&path, b"good").unwrap();
        touch_modified(&path).unwrap();
        let stamped = std::fs::metadata(&path).unwrap().modified().unwrap();
        assert!(std::fs::metadata(&input).unwrap().modified().unwrap() <= stamped, "older than its input");
        std::fs::write(&path, b"bad!").unwrap();
        assert_ne!(std::fs::metadata(&path).unwrap().modified().unwrap(), stamped);
    }
}

#[cfg(unix)]
#[test]
fn touching_a_symlink_updates_only_the_targets_modification_time() {
    use std::time::{Duration, UNIX_EPOCH};
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("output");
    let alias = dir.path().join("alias");
    let file = File::create(&path).unwrap();
    std::os::unix::fs::symlink(&path, &alias).unwrap();
    let old = UNIX_EPOCH + Duration::from_secs(1_000_000_000);
    file.set_times(FileTimes::new().set_accessed(old).set_modified(old)).unwrap();
    touch_modified(&alias).unwrap();
    let meta = file.metadata().unwrap();
    assert_eq!(meta.accessed().unwrap(), old);
    assert!(meta.modified().unwrap() > old);
    assert_eq!(
        bald_input_cache_io::mtime_moves_at_writeback(&file),
        bald_input_cache_io::mtime_moves_at_writeback_at(&alias)
    );
    let invalid = dir.path().join("output\0suffix");
    assert!(bald_input_cache_io::mtime_moves_at_writeback_at(&invalid));
    assert_eq!(touch_modified(&invalid).unwrap_err().kind(), std::io::ErrorKind::InvalidInput);
}

#[test]
fn touching_a_missing_output_reports_the_error() {
    let path = std::env::temp_dir().join(format!(
        "bald-missing-touch-output-{}-{:?}",
        std::process::id(),
        std::thread::current().id()
    ));
    assert_eq!(touch_modified(&path).unwrap_err().kind(), std::io::ErrorKind::NotFound);
}

#[test]
fn patch_candidate_read_rejects_a_replaced_file() {
    let stem = format!("bald-stable-patch-read-{}-{:?}", std::process::id(), std::thread::current().id());
    let path = std::env::temp_dir().join(&stem);
    let replacement = std::env::temp_dir().join(format!("{stem}-replacement"));
    std::fs::write(&path, b"old").unwrap();
    let before = stat_file(&std::fs::File::open(&path).unwrap()).unwrap();
    let (data, time) = read_stable_patch_candidate(path.to_str().unwrap(), before, 3).unwrap();
    assert_eq!(data, b"old");
    assert_eq!(time.mtime_ns, before.mtime_ns);

    // Same path and length, different inode: the stat sweep's proof no
    // longer describes the descriptor that would be read.
    std::fs::write(&replacement, b"new").unwrap();
    std::fs::rename(&replacement, &path).unwrap();
    assert!(read_stable_patch_candidate(path.to_str().unwrap(), before, 3).is_none());
    let _ = std::fs::remove_file(path);
}

/// Temporary files are on a local disk: the output's times are settled while
/// the build still waits, not once it goes on.
#[cfg(windows)]
#[test]
fn times_on_local_windows_volumes_are_final() {
    let file = tempfile::NamedTempFile::new().unwrap();
    assert!(!bald_input_cache_io::mtime_moves_at_writeback(file.as_file()));
    assert!(!bald_input_cache_io::mtime_moves_at_writeback_at(file.path()));
    assert!(!bald_input_cache_io::mtime_moves_at_writeback_at(file.path().parent().unwrap()));
    assert!(bald_input_cache_io::mtime_moves_at_writeback_at(std::path::Path::new(r"\\.\NUL")));
}

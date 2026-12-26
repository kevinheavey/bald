//! `replace_changed` publishes exactly `new`, whatever it shares with `old`.

fn check(old: &[u8], new: &[u8]) {
    let directory = tempfile::tempdir().unwrap();
    let path = directory.path().join("state");
    std::fs::write(&path, old).unwrap();
    let mapped = std::fs::read(&path).unwrap();
    bald_output_clone::replace_changed(&path, &mapped, new).unwrap();
    assert!(std::fs::read(&path).unwrap() == new, "{} -> {} bytes", old.len(), new.len());
    let left: Vec<_> = std::fs::read_dir(directory.path()).unwrap().map(|entry| entry.unwrap().file_name()).collect();
    assert_eq!(left, ["state"], "no working file is left behind");
}

#[test]
fn writes_what_changed_and_keeps_the_rest() {
    let old: Vec<u8> = (0..200_000u32).map(|i| (i % 251) as u8).collect();
    let mut header = old.clone();
    header[8..24].fill(7);
    header[199_990..].fill(9);
    check(&old, &header);
    check(&old, &old);
    let mut scattered = old.clone();
    for at in [0, 16 << 10, (16 << 10) + 1, 100_000, 199_999] {
        scattered[at] ^= 0xff;
    }
    check(&old, &scattered);
    let mut grown = old.clone();
    grown.extend_from_slice(&[3; 40_000]);
    check(&old, &grown);
    check(&old, &old[..70_000]);
    check(&old, &[]);
    check(&[], &old);
}

#[test]
fn a_file_that_is_not_old_is_written_whole() {
    let directory = tempfile::tempdir().unwrap();
    let path = directory.path().join("state");
    std::fs::write(&path, [1u8; 50_000]).unwrap();
    // The caller's view is stale: another length than the file.
    bald_output_clone::replace_changed(&path, &[1u8; 49_000], &[2u8; 50_000]).unwrap();
    assert_eq!(std::fs::read(&path).unwrap(), [2u8; 50_000]);
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
#[test]
fn mapped_updates_release_the_reader_and_recheck_the_file() {
    use std::os::unix::fs::MetadataExt as _;
    let directory = tempfile::tempdir().unwrap();
    let path = directory.path().join("state");
    let inode = || std::fs::metadata(&path).unwrap().ino();
    let map = || {
        let held = std::fs::File::open(&path).unwrap();
        assert!(bald_output_clone::hold(&held));
        // SAFETY: this test owns the only writers. The mapping is held
        // until replace_mapped consumes it, even across a rename.
        let bytes = unsafe { memmap2::Mmap::map(&held) }.unwrap();
        (held, bytes)
    };
    let mut next = vec![1; 100_000];
    std::fs::write(&path, &next).unwrap();
    let first = inode();
    let (held, bytes) = map();
    next.truncate(70_000);
    next[0] = 2;
    bald_output_clone::replace_mapped(&path, held, bytes, &next).unwrap();
    assert_eq!(inode(), first);
    assert_eq!(std::fs::read(&path).unwrap(), next);

    // The path now holds a different file of the same length. A partial
    // write to it would leave the middle full of unrelated bytes.
    let (held, bytes) = map();
    let other = directory.path().join("other");
    std::fs::write(&other, vec![3; next.len()]).unwrap();
    std::fs::rename(other, &path).unwrap();
    next[0] = 4;
    bald_output_clone::replace_mapped(&path, held, bytes, &next).unwrap();
    assert_eq!(std::fs::read(&path).unwrap(), next);
}

/// Who holds the file keeps the bytes it read; the next replacement, with no
/// one holding it, keeps the inode, whose pages the system has in memory.
#[cfg(any(target_os = "linux", target_os = "macos"))]
#[test]
fn writes_in_place_only_what_no_one_holds_or_shares() {
    use std::os::unix::fs::{FileExt as _, MetadataExt as _};
    let directory = tempfile::tempdir().unwrap();
    let path = directory.path().join("state");
    let inode = || std::fs::metadata(&path).unwrap().ino();
    let image = |byte: u8| {
        let mut bytes = vec![0u8; 100_000];
        bytes[50_000] = byte;
        bytes[99_999] = byte;
        bytes
    };
    let replace = |old: u8, new: u8| {
        bald_output_clone::replace_changed(&path, &image(old), &image(new)).unwrap();
        assert!(std::fs::read(&path).unwrap() == image(new));
    };
    std::fs::write(&path, image(1)).unwrap();
    let first = inode();
    let held = std::fs::File::open(&path).unwrap();
    assert!(bald_output_clone::hold(&held));
    assert!(bald_output_clone::lock_unique(&path).is_none());
    replace(1, 2);
    assert_ne!(inode(), first, "a held file is replaced, not written");
    let mut bytes = image(0);
    held.read_exact_at(&mut bytes, 0).unwrap();
    assert!(bytes == image(1), "who holds it reads what it read");

    let second = inode();
    replace(2, 3);
    assert_eq!(inode(), second, "written in place");

    // A second name for the file must not see its bytes change.
    let other = directory.path().join("other");
    std::fs::hard_link(&path, &other).unwrap();
    assert!(bald_output_clone::lock_unique(&path).is_none());
    replace(3, 4);
    assert_ne!(inode(), second);
    assert!(std::fs::read(&other).unwrap() == image(3));

    // A writer at work: what it leaves until it is done is not to be read.
    let writer = bald_output_clone::lock_unique(&path).unwrap();
    assert!(!bald_output_clone::hold(&std::fs::File::open(&path).unwrap()));
    assert!(bald_output_clone::lock_unique(&path).is_none());
    drop(writer);
    let link = directory.path().join("link");
    std::os::unix::fs::symlink(&path, &link).unwrap();
    assert!(bald_output_clone::lock_unique(&link).is_none());
}

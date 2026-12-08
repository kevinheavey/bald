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

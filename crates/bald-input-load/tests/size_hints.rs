use bald_input_cache_state as cache;
use bald_input_load::{InputContext, mmap_archive_member};
use bald_input_storage::LinkStorage;

#[test]
fn size_hints_never_change_the_bytes_read() {
    let dir = tempfile::tempdir().unwrap();
    let storage = LinkStorage::new();
    let context = InputContext::new(&storage, cache::CacheHandles::new(None).recorder(), false, false, None);
    for len in [0usize, 100, 4096, 70_000, 300_000] {
        let path = dir.path().join(format!("f{len}"));
        let bytes: Vec<u8> = (0..len).map(|i| (i * 7 + len) as u8).collect();
        std::fs::write(&path, &bytes).unwrap();
        for hint in [0, len / 2, len, len + 1, 2 * len + 10, 200_000, usize::MAX] {
            let (data, _) =
                bald_test_support_par::par(|par| mmap_archive_member(par, &context, &path, Some(hint), 0)).unwrap();
            assert_eq!(data, bytes.as_slice(), "len {len} hint {hint}");
        }
    }
}

#[cfg(target_os = "linux")]
#[test]
fn mapping_sized_hint_still_reads_a_pipe() {
    use std::io::Write as _;
    use std::os::fd::AsRawFd;
    let (reader, mut writer) = std::io::pipe().unwrap();
    let bytes = b"pipe member with a stale archive size";
    writer.write_all(bytes).unwrap();
    drop(writer);
    let path = std::path::PathBuf::from(format!("/proc/self/fd/{}", reader.as_raw_fd()));
    let storage = LinkStorage::new();
    let context = InputContext::new(&storage, cache::CacheHandles::new(None).recorder(), false, false, None);
    let (data, _) =
        bald_test_support_par::par(|par| mmap_archive_member(par, &context, &path, Some(1 << 20), 0)).unwrap();
    assert_eq!(data, bytes);
}

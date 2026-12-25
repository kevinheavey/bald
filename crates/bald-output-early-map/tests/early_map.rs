#![cfg(windows)]
use bald_output_early_map::map::EarlyMap;
use std::io::{Read as _, Seek as _};

const MIB: usize = 1 << 20;

fn fresh(directory: &std::path::Path) -> std::fs::File {
    std::fs::OpenOptions::new().read(true).write(true).create_new(true).open(directory.join("out.pdb")).unwrap()
}

#[test]
fn pieces_mapped_as_the_bound_rises_make_one_exactly_sized_file() {
    let directory = tempfile::tempdir().unwrap();
    let mut map = EarlyMap::new(fresh(directory.path())).ok().unwrap();
    // Bounds that are not view-aligned map only up to the last boundary below.
    map.grow(3 * MIB + 1000, 2).unwrap();
    map.grow(10 * MIB + 70_000, 2).unwrap();
    map.grow(5 * MIB, 2).unwrap(); // a lower bound never shrinks the mapping
    // The helpers fault the mapped pages in while the link would go on.
    let deadline = std::time::Instant::now() + std::time::Duration::from_secs(10);
    while map.faulted() < 8 * MIB && std::time::Instant::now() < deadline {
        std::thread::sleep(std::time::Duration::from_millis(1));
    }
    assert!(map.faulted() >= 8 * MIB);
    let size = 12 * MIB + 3 * 4096;
    let bytes = map.finish(size).unwrap().unwrap();
    assert_eq!(bytes.len(), size);
    assert!(bytes.iter().step_by(4096).all(|&byte| byte == 0));
    for (index, byte) in bytes.iter_mut().enumerate().step_by(997) {
        *byte = index as u8 | 1;
    }
    let mut file = map.into_file();
    assert_eq!(file.metadata().unwrap().len(), size as u64);
    let mut written = Vec::new();
    file.rewind().unwrap();
    file.read_to_end(&mut written).unwrap();
    for (index, &byte) in written.iter().enumerate() {
        assert_eq!(byte, if index % 997 == 0 { index as u8 | 1 } else { 0 }, "byte {index}");
    }
}

#[test]
fn a_final_size_below_the_mapping_is_refused_and_the_file_kept() {
    let directory = tempfile::tempdir().unwrap();
    let mut map = EarlyMap::new(fresh(directory.path())).ok().unwrap();
    map.grow(4 * MIB, 1).unwrap();
    assert!(map.finish(MIB).unwrap().is_none());
    let file = map.into_file();
    // Unmapped, the file can be cut to the size the writer needs.
    file.set_len(MIB as u64).unwrap();
    assert_eq!(file.metadata().unwrap().len(), MIB as u64);
}

#[test]
fn finishing_without_a_bound_maps_the_whole_file() {
    let directory = tempfile::tempdir().unwrap();
    let mut map = EarlyMap::new(fresh(directory.path())).ok().unwrap();
    let bytes = map.finish(MIB + 4096).unwrap().unwrap();
    bytes[MIB + 4095] = 9;
    assert_eq!(map.faulted(), 0);
    drop(map);
}

#[test]
fn the_views_alone_leave_no_writer_of_the_file() {
    use std::os::windows::fs::OpenOptionsExt as _;
    const FILE_SHARE_READ: u32 = 1;
    let directory = tempfile::tempdir().unwrap();
    let mut map = EarlyMap::new(fresh(directory.path())).ok().unwrap();
    map.finish(MIB).unwrap().unwrap()[5] = 9;
    let views = map.into_views();
    let mut written = Vec::new();
    std::fs::File::options()
        .read(true)
        .share_mode(FILE_SHARE_READ)
        .open(directory.path().join("out.pdb"))
        .unwrap()
        .read_to_end(&mut written)
        .unwrap();
    assert_eq!((written.len(), written[5]), (MIB, 9));
    drop(views);
}

#[test]
fn abandoning_active_helpers_releases_every_view_before_close() {
    let directory = tempfile::tempdir().unwrap();
    let mut map = EarlyMap::new(fresh(directory.path())).ok().unwrap();
    map.grow(4 * MIB, 2).unwrap();
    map.grow(8 * MIB, 2).unwrap();
    drop(map);
    // A live mapping would prevent truncation on Windows.
    let file = std::fs::File::create(directory.path().join("out.pdb")).unwrap();
    assert_eq!(file.metadata().unwrap().len(), 0);
}

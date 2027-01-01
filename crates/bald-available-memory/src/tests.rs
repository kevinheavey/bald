use super::*;

#[test]
fn ancestor_limits_and_unreclaimable_file_bytes_bound_headroom() {
    let root = std::env::temp_dir().join(format!("bald-memory-headroom-{}", std::process::id()));
    let child = root.join("child");
    std::fs::create_dir_all(&child).unwrap();
    let write = |path: &Path, max: &str, used: u64, file: u64, shmem: u64, dirty: u64, wb: u64| {
        std::fs::write(path.join("memory.max"), max).unwrap();
        std::fs::write(path.join("memory.current"), used.to_string()).unwrap();
        std::fs::write(
            path.join("memory.stat"),
            format!("file {file}\nshmem {shmem}\nfile_dirty {dirty}\nfile_writeback {wb}\n"),
        )
        .unwrap();
    };
    write(&root, "1000", 900, 800, 200, 100, 50);
    write(&child, "max", 0, 0, 0, 0, 0);
    assert_eq!(limited(&root, &child, 2000), Some(550));
    assert_eq!(limited(&root, &child, 300), Some(300));
    write(&child, "400", 350, 100, 0, 10, 20);
    assert_eq!(limited(&root, &child, 2000), Some(120));
    write(&child, "400", 500, 200, 0, 10, 20);
    assert_eq!(limited(&root, &child, 2000), Some(70));
    std::fs::write(child.join("memory.max"), "invalid").unwrap();
    assert_eq!(limited(&root, &child, 2000), None);
    std::fs::remove_dir_all(root).unwrap();
}

#[test]
fn counts_only_free_normal_blocks_large_enough_for_huge_pages() {
    const HUGE: usize = 2 << 20;
    let data = "Node 0, zone Normal 1 2 3 4 5 6 7 8 9 10 11\nNode 0, zone DMA32 0 0 0 0 0 0 0 0 0 99 99";
    assert_eq!(free_block_bytes(data, 4096, HUGE), (10 + 22) * HUGE);
    assert_eq!(free_block_bytes(data, 65536, HUGE), (6 + 14 + 32 + 72 + 160 + 352) * HUGE);
    assert_eq!(free_block_bytes(data, 0, HUGE), 0);
    assert_eq!(free_block_bytes("Node 0, zone Normal 0 0 1", 4096, HUGE), 0);
}

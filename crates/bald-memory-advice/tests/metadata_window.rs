//! A test of its own process: the policy is process-wide.
#![cfg(target_os = "linux")]
use bald_memory_advice::{
    LARGE_METADATA_INPUTS, arena_huge_min, configure, metadata_pages, metadata_resolved, turn_thp_off,
};
use nix::sys::prctl::get_thp_disable;

/// Free blocks of 2 MiB (order 9) and more, with 4 KiB pages.
fn free_huge_bytes() -> u64 {
    let buddy = std::fs::read_to_string("/proc/buddyinfo").unwrap_or_default();
    let normal = buddy.lines().filter_map(|line| line.split_once(" Normal ").map(|(_, counts)| counts));
    let blocks = |counts: &str| -> u64 {
        let counts = counts.split_whitespace().map(|count| count.parse::<u64>().unwrap()).enumerate();
        counts.filter(|&(order, _)| order >= 9).map(|(order, count)| count << order).sum()
    };
    normal.map(blocks).sum::<u64>() * 4096
}

#[test]
fn only_an_advised_link_keeps_the_window_open_after_resolution() {
    turn_thp_off();
    // Small metadata sets keep to small pages however much is free.
    configure(1 << 20);
    metadata_pages(true);
    assert_eq!(get_thp_disable(), Ok(false));
    metadata_resolved();
    assert_eq!(get_thp_disable(), Ok(true));
    assert_eq!(arena_huge_min(Some(48)), 16 << 20);

    // A large link can keep its window through layout when there are
    // enough free blocks for advice and the pressure watch allows it.
    for inputs in [u64::MAX, LARGE_METADATA_INPUTS] {
        configure(inputs);
        metadata_pages(true);
        metadata_resolved();
        // More than the link asks for, as other processes use memory too.
        if free_huge_bytes() >= 1 << 30 {
            assert_eq!(get_thp_disable(), Ok(false));
            assert_eq!(arena_huge_min(Some(48)), 2 << 20);
        }
        metadata_pages(false);
        assert_eq!(get_thp_disable(), Ok(true));
    }
}

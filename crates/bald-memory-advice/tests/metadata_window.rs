//! A test of its own process: the policy is process-wide.
#![cfg(target_os = "linux")]
use bald_memory_advice::{LARGE_METADATA_INPUTS, configure, metadata_pages, metadata_resolved, turn_thp_off};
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
    // No host has this much free: the window ends with resolution.
    configure(u64::MAX);
    metadata_pages(true);
    assert_eq!(get_thp_disable(), Ok(false));
    metadata_resolved();
    assert_eq!(get_thp_disable(), Ok(true));

    // Small metadata sets keep to small pages however much is free.
    configure(1 << 20);
    metadata_pages(true);
    metadata_resolved();
    assert_eq!(get_thp_disable(), Ok(true));

    // A large link's window closes after layout if there was enough free.
    configure(LARGE_METADATA_INPUTS);
    metadata_pages(true);
    metadata_resolved();
    // Eight times what the link asks for, as other processes use memory too.
    if free_huge_bytes() >= 4 << 30 {
        assert_eq!(get_thp_disable(), Ok(false));
    }
    metadata_pages(false);
    assert_eq!(get_thp_disable(), Ok(true));
}

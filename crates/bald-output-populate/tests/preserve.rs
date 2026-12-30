#![cfg(target_os = "linux")]

use bald_output_populate::control::Control;
use memmap2::MmapMut;
use std::sync::Arc;

enum Initial<'a> {
    Fresh(usize),
    Written(&'a [u8]),
}

fn start(
    initial: Initial<'_>,
    control: &Arc<Control>,
    workers: usize,
    reused: bool,
) -> (usize, impl FnOnce() -> MmapMut + use<>) {
    use std::io::Write as _;
    let mut file = tempfile::tempfile().unwrap();
    match initial {
        Initial::Fresh(len) => file.set_len(len as u64).unwrap(),
        Initial::Written(bytes) => file.write_all(bytes).unwrap(),
    }
    // SAFETY: the anonymous file has no other handles. Only the preparation
    // worker receives it, and the join closure drops it before returning the map.
    let map = unsafe { MmapMut::map_mut(&file).unwrap() };
    let address = map.as_ptr().addr();
    let handle = bald_output_populate::start(file, map, control.clone(), workers, reused);
    (address, move || {
        let (file, map) = handle.join().unwrap();
        assert_eq!(file.metadata().unwrap().len(), map.len() as u64);
        map
    })
}

#[test]
fn preparing_existing_pages_preserves_every_byte_and_length() {
    let bytes: Vec<_> = (0..(2 * 1024 * 1024 + 17)).map(|n| (n % 251) as u8).collect();
    let control = Arc::new(Control::new(usize::MAX));
    let (_, join) = start(Initial::Written(&bytes), &control, 4, true);
    let map = join();
    assert_eq!(&*map, bytes.as_slice());
}

/// Pages of `[address, address + len)` mapped into this process (what RSS
/// counts), from `/proc/self/pagemap`'s present bit. Page-cache residency
/// would also count readahead neighbours that no worker touched.
fn resident_pages(address: usize, len: usize) -> usize {
    use std::io::{Read as _, Seek as _};
    let page = 4096;
    let mut pagemap = std::fs::File::open("/proc/self/pagemap").unwrap();
    pagemap.seek(std::io::SeekFrom::Start((address / page * 8) as u64)).unwrap();
    let mut entries = vec![0u8; len / page * 8];
    pagemap.read_exact(&mut entries).unwrap();
    entries.as_chunks::<8>().0.iter().filter(|e| u64::from_le_bytes(**e) >> 63 == 1).count()
}

fn wait_for(mut done: impl FnMut() -> bool) {
    let start = std::time::Instant::now();
    while !done() {
        assert!(start.elapsed().as_secs() < 10, "preparation never got there");
        std::thread::sleep(std::time::Duration::from_millis(2));
    }
}

#[test]
fn fresh_preparation_waits_at_its_limit_until_settled() {
    const MIB: usize = 1 << 20;
    let control = Arc::new(Control::new(2 * MIB));
    let (address, join) = start(Initial::Fresh(8 * MIB), &control, 2, false);
    wait_for(|| resident_pages(address, 2 * MIB) == 2 * MIB / 4096);
    std::thread::sleep(std::time::Duration::from_millis(50));
    assert_eq!(resident_pages(address + 2 * MIB, 6 * MIB), 0, "prepared past the limit");
    control.settle_at(8 * MIB);
    wait_for(|| resident_pages(address, 8 * MIB) == 8 * MIB / 4096);
    control.stop();
    let map = join();
    assert!(map.iter().all(|&b| b == 0));
}

#[test]
fn fresh_preparation_pauses_at_a_fast_hold_until_settled() {
    const MIB: usize = 1 << 20;
    for (rate, pauses) in [(0, true), (usize::MAX, false)] {
        let control = Arc::new(Control::new(8 * MIB));
        control.hold_while_fast(2 * MIB, rate);
        let (address, join) = start(Initial::Fresh(8 * MIB), &control, 2, false);
        wait_for(|| resident_pages(address, 2 * MIB) == 2 * MIB / 4096);
        if pauses {
            std::thread::sleep(std::time::Duration::from_millis(50));
            let past = resident_pages(address + 2 * MIB, 6 * MIB);
            assert_eq!(past, 0, "prepared past the hold");
            control.settle_at(8 * MIB);
        }
        wait_for(|| resident_pages(address, 8 * MIB) == 8 * MIB / 4096);
        control.stop();
        let map = join();
        assert!(map.iter().all(|&b| b == 0));
    }
}

#[cfg(target_os = "linux")]
#[test]
fn a_failed_reservation_prepares_nothing() {
    const MIB: usize = 1 << 20;
    let control = Arc::new(Control::new(8 * MIB));
    // No filesystem reserves this much, so the fallocate fails.
    control.reserve_first(1 << 62);
    let (address, join) = start(Initial::Fresh(8 * MIB), &control, 2, false);
    let _map = join();
    assert!(control.failed());
    assert!(!control.covers_mapping(8 * MIB));
    assert_eq!(resident_pages(address, 8 * MIB), 0, "prepared without a reservation");
}

#[test]
fn deferred_preparation_waits_for_resume_and_preserves_existing_pages() {
    const MIB: usize = 1 << 20;
    for reused in [false, true] {
        let expected: Vec<_> = (0..8 * MIB).map(|n| if reused { (n % 251) as u8 } else { 0 }).collect();
        let initial = if reused { Initial::Written(&expected) } else { Initial::Fresh(expected.len()) };
        let control = Arc::new(Control::new(expected.len()).with_deferred_start());
        let (address, join) = start(initial, &control, 4, reused);
        std::thread::sleep(std::time::Duration::from_millis(20));
        assert_eq!(resident_pages(address, expected.len()), 0);
        control.resume();
        wait_for(|| resident_pages(address, expected.len()) == expected.len() / 4096);
        control.stop();
        let map = join();
        assert_eq!(&*map, expected);
    }
}

#[test]
fn stopping_fresh_or_reused_deferred_preparation_does_not_require_resume() {
    for reused in [false, true] {
        let expected = vec![if reused { 0xa5 } else { 0 }; 8192];
        let control = Arc::new(Control::new(expected.len()).with_deferred_start());
        let (address, join) = start(Initial::Written(&expected), &control, 4, reused);
        control.stop();
        let map = join();
        assert_eq!(resident_pages(address, expected.len()), 0);
        assert_eq!(&*map, expected);
    }
}

#[test]
fn reused_prefix_waits_for_release_or_cancellation_and_preserves_partial_tail() {
    const MIB: usize = 1 << 20;
    for release in [false, true] {
        let bytes: Vec<_> = (0..8 * MIB + 17).map(|n| (n % 251) as u8).collect();
        let control = Arc::new(Control::new(2 * MIB));
        let (address, join) = start(Initial::Written(&bytes), &control, 4, true);
        wait_for(|| resident_pages(address, 2 * MIB) == 2 * MIB / 4096);
        std::thread::sleep(std::time::Duration::from_millis(50));
        let mapped = bytes.len().next_multiple_of(4096);
        assert_eq!(resident_pages(address + 2 * MIB, mapped - 2 * MIB), 0);
        if release {
            control.settle_at(bytes.len());
            wait_for(|| resident_pages(address, mapped) == mapped / 4096);
        }
        control.stop();
        let map = join();
        if !release {
            assert_eq!(resident_pages(address + 2 * MIB, mapped - 2 * MIB), 0);
        }
        assert_eq!(&*map, bytes.as_slice());
    }
}

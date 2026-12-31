use bald_alloc_pages::{CHUNK, PAGE, PREFER_HUGE_PAGES, outside_alloc, outside_dealloc, outside_realloc, system_heap};
use core::alloc::Layout;
use std::sync::atomic::Ordering;

fn allocation<const ZERO: bool>(size: usize, align: usize, grown: usize) {
    let first = Layout::from_size_align(size, align).unwrap();
    let next = Layout::from_size_align(grown, align).unwrap();
    let small = Layout::from_size_align(37, align).unwrap();
    unsafe {
        let p = outside_alloc::<ZERO>(first);
        assert!(!p.is_null());
        assert_eq!(p.align_offset(align), 0);
        println!("alloc {} {} {}", p as usize, size, align);
        if ZERO {
            for i in 0..size {
                assert_eq!(p.add(i).read(), 0);
            }
        }
        for i in 0..size {
            p.add(i).write((1 + i % 251) as u8);
        }
        let q = outside_realloc(p, first, grown);
        assert!(!q.is_null());
        assert_eq!(q.align_offset(align), 0);
        println!("grow {} {} {}", q as usize, grown, align);
        for i in 0..size {
            assert_eq!(q.add(i).read(), (1 + i % 251) as u8);
        }
        let r = outside_realloc(q, next, small.size());
        assert!(!r.is_null());
        assert_eq!(r.align_offset(align), 0);
        for i in 0..small.size() {
            assert_eq!(r.add(i).read(), (1 + i % 251) as u8);
        }
        outside_dealloc(r, small);
    }
}

fn refused(align: usize) {
    // Beyond x86-64 user address space, but still a valid nonzero Layout.
    let huge = core::hint::black_box(1usize << 59);
    let impossible = Layout::from_size_align(huge, align).unwrap();
    let small = Layout::from_size_align(64, align).unwrap();
    unsafe {
        assert!(core::hint::black_box(outside_alloc::<false>(impossible)).is_null());
        assert!(core::hint::black_box(outside_alloc::<true>(impossible)).is_null());
        let old = outside_alloc::<false>(small);
        assert!(!old.is_null());
        old.write(53);
        old.add(63).write(0x95);
        assert!(core::hint::black_box(outside_realloc(old, small, huge)).is_null());
        assert_eq!(old.read(), 53);
        assert_eq!(old.add(63).read(), 0x95);
        outside_dealloc(old, small);
    }
}

fn main() {
    let cpus = std::thread::available_parallelism().map_or(1, std::num::NonZeroUsize::get);
    println!("cpus {}", cpus);
    system_heap::retain_buffers();
    system_heap::limit_native_arenas();
    system_heap::restore_native_arenas();
    assert!(!PREFER_HUGE_PAGES.load(Ordering::Relaxed));
    allocation::<true>(CHUNK, PAGE, CHUNK + PAGE);
    PREFER_HUGE_PAGES.store(true, Ordering::Relaxed);
    allocation::<false>(CHUNK - 1, 8, CHUNK);
    allocation::<true>(CHUNK, 16, CHUNK + PAGE + 1);
    allocation::<true>(CHUNK + 1, PAGE, CHUNK + 2 * PAGE - 1);
    allocation::<false>(CHUNK + PAGE, 65536, 2 * CHUNK);
    refused(8);
    refused(PAGE);
    println!("complete");
}

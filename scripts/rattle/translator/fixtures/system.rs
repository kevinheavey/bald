use core::alloc::Layout;
use rt_system::{GlobalAlloc, System};

fn check(size: usize, align: usize) {
    let first = Layout::from_size_align(size, align).unwrap();
    let bigger = Layout::from_size_align(3 * size + 1, align).unwrap();
    let small = Layout::from_size_align(size / 2 + 1, align).unwrap();
    unsafe {
        let ptr = System.alloc_zeroed(first);
        assert!(!ptr.is_null());
        assert_eq!(ptr.align_offset(align), 0);
        for i in 0..size {
            assert_eq!(ptr.add(i).read(), 0);
            ptr.add(i).write((1 + i % 251) as u8);
        }
        let new = System.realloc(ptr, first, bigger.size());
        assert!(!new.is_null());
        assert_eq!(new.align_offset(align), 0);
        for i in 0..size {
            assert_eq!(new.add(i).read(), (1 + i % 251) as u8);
        }
        let p = System.realloc(new, bigger, small.size());
        assert!(!p.is_null());
        assert_eq!(p.align_offset(align), 0);
        for i in 0..small.size() {
            assert_eq!(p.add(i).read(), (1 + i % 251) as u8);
        }
        System.dealloc(p, small);
    }
}

fn failure(align: usize) {
    let huge = core::hint::black_box(1usize << 59);
    let large = Layout::from_size_align(huge, align).unwrap();
    let first = Layout::from_size_align(32, align).unwrap();
    unsafe {
        assert!(core::hint::black_box(System.alloc(large)).is_null());
        assert!(core::hint::black_box(System.alloc_zeroed(large)).is_null());
        let p = System.alloc(first);
        assert!(!p.is_null());
        p.write(133);
        p.add(31).write(207);
        assert!(core::hint::black_box(System.realloc(p, first, huge)).is_null());
        assert_eq!(p.read(), 133);
        assert_eq!(p.add(31).read(), 207);
        System.dealloc(p, first);
    }
}

fn main() {
    let mut count = 0usize;
    for power in 0..=16 {
        let align = 1usize << power;
        for n in [1usize, 2, 3, 4, 7, 8, 15, 16, 17, 31, 64, 127, 1023, 2048, 4096, 4097] {
            check(n, align);
            count += 1;
        }
        failure(align);
    }
    println!("{count}");
}

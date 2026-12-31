use allocator_api2::alloc::{AllocError, Allocator, Layout};
use core::cell::Cell;
use core::ptr::NonNull;

use allocator_api2::boxed::Box;
use std::alloc::System;

fn table(chunks: &[(usize, usize)]) -> &'static mut [(usize, usize)] {
    let Ok(buffer) = Box::<[(usize, usize)], _>::try_new_uninit_slice_in(chunks.len(), System) else {
        panic!("allocation failed")
    };
    Box::leak(buffer).write_copy_of_slice(chunks)
}
pub fn run() {
    ownership();
    destruction();
    let mut map = hashbrown::HashMap::new();
    for &(n, m) in table(&[(1, 3), (2, 9), (1, 12)]).iter() {
        map.insert(n, m);
    }
    let empty = table(&[]);
    println!("{} {} {} {}", map.len(), map[&1], map[&2], empty.len());
}

struct Log {
    attempts: Cell<usize>,
    releases: Cell<usize>,
    allocators: Cell<usize>,
    address: Cell<*mut u8>,
}

// One allocation at a time. The caller specifies the layout independently
// of the library, so changing both allocation and release is observable.
struct Recorder<'a>(&'a Log, usize, usize, bool);

impl Drop for Recorder<'_> {
    fn drop(&mut self) {
        self.0.allocators.set(self.0.allocators.get() + 1);
    }
}

// SAFETY: successful allocations and their exact layouts pass through to
// System. A rejected request never creates an allocation.
unsafe impl Allocator for Recorder<'_> {
    fn allocate(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
        self.0.attempts.set(self.0.attempts.get() + 1);
        assert_eq!(layout.size(), self.1);
        assert_eq!(layout.align(), self.2);
        if self.3 {
            return Err(AllocError);
        }
        let block = System.allocate(layout)?;
        self.0.address.set(block.cast::<u8>().as_ptr());
        Ok(block)
    }
    unsafe fn deallocate(&self, ptr: NonNull<u8>, layout: Layout) {
        self.0.releases.set(self.0.releases.get() + 1);
        assert_eq!(layout.size(), self.1);
        assert_eq!(layout.align(), self.2);
        if layout.size() != 0 {
            assert!(self.0.address.get() == ptr.as_ptr());
            self.0.address.set(core::ptr::null_mut());
        }
        unsafe {
            System.deallocate(ptr, layout);
        }
    }
}

#[repr(align(64))]
struct Empty;
#[repr(align(64))]
struct Wide(u64);

fn ownership() {
    let log = Log {
        attempts: Cell::new(0),
        releases: Cell::new(0),
        allocators: Cell::new(0),
        address: Cell::new(core::ptr::null_mut()),
    };
    {
        let Ok(mut slots) = Box::<[u32], _>::try_new_uninit_slice_in(5, Recorder(&log, 20, 4, false)) else {
            panic!("regular allocation")
        };
        let values = slots.write_copy_of_slice(&[5, 4, 3, 2, 1]);
        assert!(values.as_mut_ptr().cast::<u8>() == log.address.get());
        assert_eq!(values[3], 2);
    }
    {
        let Ok(mut slots) = Box::<[Wide], _>::try_new_uninit_slice_in(7, Recorder(&log, 448, 64, false)) else {
            panic!("aligned allocation")
        };
        assert_eq!(slots.len(), 7);
        assert_eq!(slots[6].write(Wide(5)).0, 5);
    }
    {
        let Ok(slots) = Box::<[Empty], _>::try_new_uninit_slice_in(123, Recorder(&log, 0, 64, false)) else {
            panic!("zero sized allocation")
        };
        assert_eq!(slots.len(), 123);
    }
    {
        let Ok(slots) = Box::<[u64], _>::try_new_uninit_slice_in(0, Recorder(&log, 0, 8, false)) else {
            panic!("empty allocation")
        };
        assert_eq!(slots.len(), 0);
    }
    if let Ok(_) = Box::<[usize], _>::try_new_uninit_slice_in(10, Recorder(&log, 80, 8, true)) {
        panic!("allocator failure ignored");
    }
    if let Ok(_) = Box::<[usize], _>::try_new_uninit_slice_in(usize::MAX, Recorder(&log, 0, 8, false)) {
        panic!("overflow ignored");
    }
    assert!(log.address.get().is_null());
    assert_eq!(log.attempts.get(), 3);
    assert_eq!(log.releases.get(), 4);
    assert_eq!(log.allocators.get(), 6);
    println!("alloc {} {} {}", log.attempts.get(), log.releases.get(), log.allocators.get());
}

struct Item<'a>(usize, &'a Cell<usize>);
impl Drop for Item<'_> {
    fn drop(&mut self) {
        self.1.set(self.1.get() + 1);
    }
}

fn destruction() {
    let count = Cell::new(0usize);
    let mut sum = 0;
    {
        let mut map = hashbrown::HashMap::new();
        for i in 0..4096usize {
            map.insert(i, Item(i, &count));
        }
        map.reserve(8192);
        for i in 0..2048usize {
            let Some(element) = map.remove(&(2 * i)) else { panic!("missing key") };
            sum += element.0;
        }
        assert_eq!(count.get(), 2048);
        for i in 0..1024usize {
            map.insert(2 * i + 1, Item(0, &count));
        }
        assert_eq!(count.get(), 3072);
        map.clear();
        assert_eq!(count.get(), 5120);
        map.insert(0, Item(42, &count));
    }
    assert_eq!(count.get(), 5121);
    assert_eq!(sum, 4192256);
    println!("table {sum} {}", count.get());
}

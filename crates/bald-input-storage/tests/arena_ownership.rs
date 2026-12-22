use bald_input_storage::LinkStorage;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};

struct Count(Arc<AtomicUsize>);
impl Drop for Count {
    fn drop(&mut self) {
        self.0.fetch_add(1, Ordering::SeqCst);
    }
}

#[test]
fn parallel_allocations_and_owner_switches_keep_live_ranges_disjoint() {
    let first = LinkStorage::new();
    let second = LinkStorage::new();
    std::thread::scope(|scope| {
        for worker in 0..8u8 {
            let first = &first;
            let second = &second;
            scope.spawn(move || {
                let mut live = Vec::new();
                for round in 0..128u8 {
                    let owner = if round % 2 == 0 { first } else { second };
                    let bytes = owner.with_arena(|a| a.alloc(17 + usize::from(round)));
                    assert!(bytes.iter().all(|&b| b == 0));
                    bytes.fill(worker ^ round);
                    live.push((bytes, worker ^ round));
                }
                for (bytes, expected) in live {
                    assert!(bytes.iter().all(|&b| b == expected));
                }
            });
        }
    });
}

#[test]
fn prefaulted_slices_are_zeroed_across_page_and_worker_boundaries() {
    let storage = LinkStorage::new();
    let pool = rayon::ThreadPoolBuilder::new().num_threads(4).build().unwrap();
    bald_test_support_par::install(&pool, |par| {
        for len in [0, 1, 511, 512, 513, 1024, 65_537] {
            storage.with_arena(|a| {
                let first = a.slice_sparse_prefault::<u64>(len);
                assert!(first.iter().all(|&word| word == 0));
                first.fill(u64::MAX);
                let second = a.slice_parallel_prefault::<u64>(par, len);
                assert!(second.iter().all(|&word| word == 0));
                assert!(first.iter().all(|&word| word == u64::MAX));
            });
        }
    });
}

#[test]
fn generated_slices_cover_each_index_and_recover_after_unwinding() {
    let storage = LinkStorage::new();
    storage.with_arena(|a| {
        let empty = a.slice_with::<u8>(0, |_| unreachable!());
        assert!(empty.is_empty());
        let first = a.slice_with(4, |i| i + 1);
        assert!(
            catch_unwind(AssertUnwindSafe(|| a.slice_with(8, |i| {
                assert_ne!(i, 3);
                i + 1
            })))
            .is_err()
        );
        assert_eq!(a.slice_zeroed::<usize>(8), &[0; 8]);
        assert_eq!(first, &[1, 2, 3, 4]);
    });
}

#[test]
fn arena_allocator_respects_requested_length_and_alignment() {
    use allocator_api2::alloc::Allocator;
    use bald_input_storage::ArenaAlloc;
    use std::alloc::Layout;

    let allocator = ArenaAlloc::new(&LinkStorage::new());
    for align in [1, 2, 4, 8, 16] {
        for len in 0..33 {
            let block = allocator.allocate(Layout::from_size_align(len, align).unwrap()).unwrap();
            assert_eq!(block.len(), len);
            assert_eq!(block.as_ptr().addr() % align, 0);
        }
    }
    assert!(allocator.allocate(Layout::from_size_align(8, 32).unwrap()).is_err());
}

#[test]
fn zero_sized_and_aligned_values_and_uninitialized_prefixes_are_valid() {
    let storage = LinkStorage::new();
    storage.with_arena(|a| {
        assert_eq!(a.alloc(0).len(), 0);
        assert_eq!(a.slice_zeroed::<()>(100).len(), 100);
        assert_eq!(a.slice_uninit::<()>(100).len(), 100);
        for _ in 0..100 {
            let value = a.boxed(0x1234_5678u64);
            assert_eq!(value as *mut u64 as usize % 8, 0);
            assert_eq!(*value, 0x1234_5678);
        }
        let slots = a.slice_uninit::<u64>(17);
        for (i, slot) in slots[..7].iter_mut().enumerate() {
            slot.write(i as u64);
        }
        // SAFETY: only the seven initialized slots are read.
        assert_eq!(unsafe { slots[6].assume_init() }, 6);
    });
}

#[test]
fn a_boxed_value_remains_mutable_after_registering_another_destructor() {
    let first = Arc::new(AtomicUsize::new(0));
    let second = Arc::new(AtomicUsize::new(0));
    let storage = LinkStorage::new();
    storage.with_arena(|a| {
        let value = a.boxed(Count(first.clone()));
        let other = a.boxed(Count(first.clone()));
        value.0 = second.clone();
        assert!(Arc::ptr_eq(&other.0, &first));
    });
    drop(storage);
    assert_eq!(first.load(Ordering::SeqCst), 1);
    assert_eq!(second.load(Ordering::SeqCst), 1);
}

#[test]
fn construction_unwind_preserves_previous_values_and_destructor_counts() {
    let drops = Arc::new(AtomicUsize::new(0));
    let storage = LinkStorage::new();
    storage.with_arena(|a| {
        a.boxed(Count(drops.clone()));
    });
    assert!(
        catch_unwind(AssertUnwindSafe(|| storage.with_arena(|a| {
            let _temporary = Count(drops.clone());
            let slots = a.slice_uninit::<u64>(20);
            slots[0].write(42);
            panic!("construction interrupted before publishing a value")
        })))
        .is_err()
    );
    assert_eq!(drops.load(Ordering::SeqCst), 1);
    storage.with_arena(|a| {
        a.boxed(Count(drops.clone()));
    });
    let clone = storage.clone();
    drop(storage);
    assert_eq!(drops.load(Ordering::SeqCst), 1);
    std::thread::spawn(move || drop(clone)).join().unwrap();
    assert_eq!(drops.load(Ordering::SeqCst), 3);
}

#[test]
fn zero_sized_drop_values_each_have_their_own_drop_record() {
    static DROPS: AtomicUsize = AtomicUsize::new(0);
    struct Zero;
    impl Drop for Zero {
        fn drop(&mut self) {
            DROPS.fetch_add(1, Ordering::SeqCst);
        }
    }
    let storage = LinkStorage::new();
    storage.with_arena(|a| {
        for _ in 0..100 {
            a.boxed(Zero);
        }
    });
    drop(storage);
    assert_eq!(DROPS.load(Ordering::SeqCst), 100);
}

#[test]
fn a_destructor_panic_never_runs_the_same_value_twice() {
    struct Panics(Arc<AtomicUsize>);
    impl Drop for Panics {
        fn drop(&mut self) {
            assert_eq!(self.0.fetch_add(1, Ordering::SeqCst), 0);
            panic!("destructor interrupted teardown");
        }
    }
    let drops = Arc::new(AtomicUsize::new(0));
    let storage = LinkStorage::new();
    storage.with_arena(|a| {
        a.boxed(Panics(drops.clone()));
    });
    assert!(catch_unwind(AssertUnwindSafe(|| drop(storage))).is_err());
    assert_eq!(drops.load(Ordering::SeqCst), 1);
}

#[test]
fn scoped_borrowed_metadata_can_read_its_owner_during_destruction() {
    struct Borrowed<'a>(&'a AtomicUsize);
    impl Drop for Borrowed<'_> {
        fn drop(&mut self) {
            self.0.fetch_add(1, Ordering::SeqCst);
        }
    }
    let drops = AtomicUsize::new(0);
    {
        let storage = LinkStorage::new();
        // SAFETY: drops outlives the final storage owner, including teardown.
        unsafe {
            storage.retain_borrowed(Borrowed(&drops));
            storage.with_arena(|a| {
                a.boxed_borrowed(Borrowed(&drops));
            });
        }
    }
    assert_eq!(drops.load(Ordering::SeqCst), 2);
}

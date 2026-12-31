use std::cell::RefCell;
use std::mem::ManuallyDrop;
use std::sync::atomic::{AtomicUsize, Ordering};

#[unsafe(no_mangle)]
pub unsafe fn no_destructor(p: *mut u64, n: usize) {
    unsafe { release(p, n) }
}

fn main() {
    struct Entry<'a> {
        order: &'a RefCell<Vec<usize>>,
        index: usize,
        fail: usize,
    }
    impl Drop for Entry<'_> {
        fn drop(&mut self) {
            self.order.borrow_mut().push(self.index);
            if self.index == self.fail {
                panic!("injected destructor failure")
            }
        }
    }
    std::panic::set_hook(Box::new(|_| {}));
    for mode in 0..3 {
        for fail in 0..=17 {
            let order = RefCell::new(Vec::new());
            let mut entries = ManuallyDrop::new(std::array::from_fn::<_, 17, _>(|index| {
                Entry { order: &order, index, fail }
            }));
            let mut slot = &mut entries[..];
            let start = slot.as_mut_ptr();
            let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| unsafe {
                match mode {
                    0 => release(start, 17),
                    1 => disarm(&mut slot),
                    _ => remainder(&mut slot.iter_mut()),
                }
            }));
            assert_eq!(result.is_err(), fail != 17);
            assert_eq!(order.into_inner(), (0..17).collect::<Vec<_>>());
        }
    }

    static COUNT: AtomicUsize = AtomicUsize::new(0);
    struct Empty;
    impl Drop for Empty {
        fn drop(&mut self) {
            COUNT.fetch_add(1, Ordering::Relaxed);
        }
    }
    let mut values = ManuallyDrop::new([const { Empty }; 4097]);
    let p = values.as_mut_ptr();
    unsafe {
        release(p, 0);
        assert_eq!(COUNT.load(Ordering::Relaxed), 0);
        release(p, 4097);
    }
    assert_eq!(COUNT.load(Ordering::Relaxed), 4097);
    println!("drops in order, complete after unwind");
}

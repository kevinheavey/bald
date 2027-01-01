// Rust reference for the separate two-writer proof experiment.
use std::mem::MaybeUninit;

pub fn pair<T: Send>(a: T, b: T) -> Vec<T> {
    let mut storage = Vec::<MaybeUninit<T>>::with_capacity(3);
    storage.resize_with(2, MaybeUninit::uninit);
    let original = storage.as_ptr();
    let (left, right) = storage.split_at_mut(1);
    std::thread::scope(|scope| {
        scope.spawn(move || {
            left[0].write(a);
        });
        right[0].write(b);
    });
    let (ptr, len, capacity) = storage.into_raw_parts();
    assert_eq!(ptr.cast_const(), original);
    // SAFETY: scoped disjoint writes both finished. The third slot is
    // spare, and the two element types have identical allocation layout.
    unsafe { Vec::from_raw_parts(ptr.cast(), len, capacity) }
}

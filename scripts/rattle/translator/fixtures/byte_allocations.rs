//! Rust-only ownership control. Use Bald's existing test allocator on
//! one thread. Count frees as well as requests, including on error paths.
use bald_test_support_alloc::{Counts, Requests};
use bstr::{BStr, BString, ByteSlice};
use std::borrow::Cow;
use std::hint::black_box;

#[global_allocator]
static REQUESTS: Requests<true> = Requests::new();

fn measured<T>(bytes: usize, frees: usize, run: impl FnOnce() -> T) -> T {
    let (value, counts) = REQUESTS.count(|| black_box(run()));
    let expected = Counts { allocations: usize::from(bytes != 0), reallocations: 0, deallocations: frees, bytes };
    assert_eq!(counts, expected);
    value
}

fn exact(data: &[u8], run: impl FnOnce() -> BString) {
    let copy = measured(data.len(), 0, run);
    assert_eq!(copy.as_slice(), data);
    assert_eq!(copy.capacity(), data.len());
    if !data.is_empty() {
        assert_ne!(copy.as_ptr(), data.as_ptr());
    }
    measured(0, usize::from(!data.is_empty()), || drop(copy));
}

fn check(data: &[u8]) {
    let n = data.len();
    let live = usize::from(n != 0);
    let view: &BStr = measured(0, 0, || data.as_bstr());
    exact(data, || BString::from(data));
    exact(data, || BString::from(view));
    if let Ok(text) = std::str::from_utf8(data) {
        exact(data, || BString::from(text));
    }
    exact(data, || Cow::<'_, BStr>::Borrowed(view).into_owned());
    let boxed = measured(n, 0, || data.to_vec().into_boxed_slice());
    let address = boxed.as_ptr();
    let owner: Box<BStr> = measured(0, 0, || boxed.into());
    assert_eq!(owner.as_ptr(), address);
    let copy = measured(n, 0, || owner.clone());
    if n != 0 {
        assert_ne!(copy.as_ptr(), address);
    }
    measured(0, live, || drop(copy));
    let bytes: Box<[u8]> = measured(0, 0, || owner.into());
    assert_eq!(bytes.as_ptr(), address);
    assert_eq!(bytes.as_ref(), data);
    measured(0, live, || drop(bytes));

    // ToOwned's inherited clone_into replaces even a large destination.
    // The allocation for a zero-length result is elided.
    let mut dest = BString::new(Vec::with_capacity(n + 97));
    measured(n, 1, || view.clone_into(&mut dest));
    assert_eq!(dest.as_slice(), data);
    assert_eq!(dest.capacity(), n);
    let address = dest.as_ptr();
    let (ok, bytes) = measured(0, 0, || match String::try_from(dest) {
        Ok(s) => (true, s.into_bytes()),
        Err(e) => (false, e.into_vec()),
    });
    assert_eq!(ok, std::str::from_utf8(data).is_ok());
    assert_eq!(address, bytes.as_ptr());
    assert_eq!(bytes, data);
    measured(0, live, || drop(bytes));

    let mut lazy: Cow<'_, BStr> = measured(0, 0, || Cow::from(view));
    let materialized = measured(n, 0, || lazy.to_mut());
    assert_eq!(materialized.as_slice(), data);
    assert_eq!(materialized.capacity(), n);
    let address = materialized.as_ptr();
    assert_eq!(address, measured(0, 0, || lazy.to_mut()).as_ptr());
    let mut target: Cow<'_, BStr> = Cow::from(BString::new(Vec::with_capacity(n + 97)));
    measured(n, 1, || target.clone_from(&lazy));
    let moved = measured(0, 0, || lazy.into_owned());
    assert_eq!(moved.as_ptr(), address);
    measured(0, live, || drop(moved));
    let borrow: Cow<'_, BStr> = Cow::from(view);
    measured(0, live, || target.clone_from(&borrow));
    assert_eq!(target.as_ptr(), data.as_ptr());
    measured(0, 0, || drop(target));
    println!("{n} {ok} {live}");
}

fn main() {
    for n in [0, 1, 2, 3, 4, 7, 8, 15, 16, 31, 32, 63, 64, 65, 255, 256, 4095, 4096, 65537] {
        for b in [0, 65, 127, 128, 192, 255] {
            check(black_box(&vec![b; n]));
        }
    }
}

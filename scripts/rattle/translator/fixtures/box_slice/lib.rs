//! Transfer exactly one allocation from the system allocator to a slice box.
use std::alloc::{Layout, alloc_zeroed};
use std::cell::Cell;
use std::mem::MaybeUninit;
use std::ptr::NonNull;
use std::rc::Rc;

unsafe fn raw<T>(ptr: *mut T, len: usize) -> Box<[T]> {
    let wide = core::ptr::slice_from_raw_parts_mut(ptr, len);
    unsafe { Box::from_raw(wide) }
}

unsafe fn borrow<T>(ptr: *mut T, len: usize) -> Box<[T]> {
    let view = unsafe { core::slice::from_raw_parts_mut(ptr, len) };
    unsafe { Box::<[T]>::from_raw(view) }
}

#[inline(never)]
pub fn detach(data: Box<[u128]>) -> *mut u128 {
    Box::into_raw(data).cast()
}

fn erase<T>(data: Box<[T]>) -> *mut u8 {
    Box::into_raw(data) as *mut u8
}

// The caller must guarantee element validity and the same allocation layout.
unsafe fn retype<A, B>(data: Box<[A]>) -> Box<[B]> {
    let original: *mut [A] = Box::into_raw(data);
    let adjusted: *mut [B] = original as *mut [B];
    unsafe { Box::<[B]>::from_raw(adjusted) }
}

fn flatten(data: Box<[[u16; 2]]>) -> Box<[u16]> {
    let len = data.len() * 2;
    let base = Box::into_raw(data) as *mut u16;
    let ptr: *mut [u16] = unsafe { core::slice::from_raw_parts_mut(base, len) };
    unsafe { Box::from_raw(ptr) }
}

fn round_trip<T>(data: Box<[T]>) -> Box<[T]> {
    let n = data.len();
    let before = data.as_ptr();
    let after = Box::into_raw(data).cast::<T>();
    assert!(before == after);
    // SAFETY: the slice still owns every element and the layout is unchanged.
    unsafe { Box::from_raw(core::ptr::slice_from_raw_parts_mut(after, n)) }
}

fn uninitialized<T>(n: usize) {
    let cells = Box::into_raw((0..n).map(|_| MaybeUninit::<T>::uninit()).collect::<Box<[_]>>()).cast::<T>();
    // SAFETY: no element was read or assumed initialized.
    drop(unsafe { Box::from_raw(core::ptr::slice_from_raw_parts_mut(cells.cast::<MaybeUninit<T>>(), n)) });
}

struct Item(Rc<Cell<usize>>);
impl Drop for Item {
    fn drop(&mut self) {
        self.0.set(self.0.get() + 1);
    }
}

fn zeros(len: usize) -> Option<Box<[u128]>> {
    let layout = Layout::array::<u128>(len).ok()?;
    let address = if len == 0 {
        NonNull::<u128>::dangling().as_ptr()
    } else {
        let ptr = unsafe { alloc_zeroed(layout) } as *mut u128;
        if ptr.is_null() {
            return None;
        }
        ptr
    };
    let data = unsafe { borrow(address, len) };
    assert!(data.as_ptr() == address);
    Some(data)
}

pub fn exercise() {
    assert!(zeros(usize::MAX).is_none());
    for n in [0usize, 1, 37, 4096] {
        let pairs = vec![[0u16, u16::MAX]; n].into_boxed_slice();
        let origin = pairs.as_ptr().cast::<i16>();
        let flat = flatten(pairs);
        let signed = unsafe { retype::<u16, i16>(flat) };
        assert!(signed.as_ptr() == origin);
        assert_eq!(signed.len(), n * 2);
        for i in 0..n {
            assert_eq!(signed[2 * i], 0);
            assert_eq!(signed[2 * i + 1], -1);
        }
        let empty = unsafe { retype::<(), [u8; 0]>(vec![(); n].into_boxed_slice()) };
        assert_eq!(empty.len(), n);
        let values = zeros(n).unwrap();
        assert_eq!(values.len(), n);
        for &v in values.iter() {
            assert_eq!(v, 0);
        }
        let before = values.as_ptr();
        let detached = detach(values);
        assert!(before == detached);
        let bytes = erase(unsafe { raw(detached, n) });
        assert!(before.cast::<u8>() == bytes);
        drop(unsafe { raw(bytes.cast::<u128>(), n) });
        let zst = round_trip(unsafe { raw(NonNull::<()>::dangling().as_ptr(), n) });
        assert_eq!(zst.len(), n);
        uninitialized::<Item>(n);
        let drops = Rc::new(Cell::new(0usize));
        let mut v = Vec::with_capacity(n);
        for _ in 0..n {
            v.push(Item(drops.clone()));
        }
        assert_eq!(v.capacity(), n);
        let addr = v.as_mut_ptr();
        core::mem::forget(v);
        let boxed = round_trip(unsafe { raw(addr, n) });
        assert!(boxed.as_ptr() == addr);
        assert_eq!(boxed.len(), n);
        assert_eq!(drops.get(), 0);
        drop(boxed);
        assert_eq!(drops.get(), n);
    }
}

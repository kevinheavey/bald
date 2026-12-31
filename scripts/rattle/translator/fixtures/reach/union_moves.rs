//! A const-capable, by-value transfer. Deliberately use import aliases and
//! reverse the order of the fields relative to the type parameters.
#![allow(unsafe_op_in_unsafe_fn)]
use core::mem::{ManuallyDrop as Held, size_of as bytes};

/// # Safety
/// The first bytes of the argument must be a valid Out. The caller
/// transfers any ownership once and accepts loss of any unused suffix.
#[inline(always)]
pub const unsafe fn transfer<In, Out>(item: In) -> Out {
    #[repr(C)]
    union Window<X, Y> {
        target: Held<Y>,
        initial: Held<X>,
    }
    assert!(bytes::<In>() >= bytes::<Out>());
    Held::into_inner(Window::<In, Out> { initial: Held::new(item) }.target)
}

#[repr(transparent)]
pub struct Wrapped<T>(pub T);

pub const LOW: u32 = unsafe { transfer(0x0102_0304_0506_0708u64) };

#[inline(never)]
pub fn narrow(x: u64) -> u32 {
    unsafe { transfer(x) }
}

#[inline(never)]
pub fn unpack(x: Wrapped<Box<u64>>) -> Box<u64> {
    unsafe { transfer(x) }
}

#[test]
fn bytes_and_owner() {
    assert_eq!(LOW, 0x0506_0708);
    for v in 0..=255u64 {
        let wide = (v << 32) | (v * 23);
        assert_eq!(narrow(wide), wide as u32);
        let b = Box::new(wide);
        let before = core::ptr::from_ref(&*b);
        let owned = unpack(Wrapped(b));
        assert_eq!(before, core::ptr::from_ref(&*owned));
        assert_eq!(*owned, wide);
    }
}

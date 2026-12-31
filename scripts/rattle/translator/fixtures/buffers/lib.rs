//! Keep array and slice conversions independently visible in machine code.
#![forbid(unsafe_code)]
#![deny(unused_imports)]
use core::cell::Cell;

#[inline(never)]
pub fn array(data: Box<[u16]>) -> Result<Box<[u16; 32768]>, Box<[u16]>> {
    data.try_into()
}

#[inline(never)]
pub fn view(data: &mut [u8]) -> &[Cell<u8>] {
    Cell::from_mut(data).as_slice_of_cells()
}

pub fn resize<T, const N: usize>(data: Box<[T]>) -> Result<Box<[T; N]>, Box<[T]>> {
    data.try_into()
}

//! The part of Kani's library that the proofs use, for type checking them
//! without Kani. See `scripts/check-kani-compile.py`. Nothing here runs.

pub use kani_macros::{Arbitrary, proof, should_panic, solver, stub, unwind};

pub trait Arbitrary: Sized {
    fn any() -> Self {
        unreachable!()
    }
}

pub fn any<T: Arbitrary>() -> T {
    T::any()
}

pub fn any_where<T: Arbitrary, F: FnOnce(&T) -> bool>(condition: F) -> T {
    let value = T::any();
    assume(condition(&value));
    value
}

pub const fn assume(_condition: bool) {}

#[macro_export]
macro_rules! cover {
    () => {
        $crate::cover!(true)
    };
    ($condition:expr $(,)?) => {
        $crate::assume($condition)
    };
    ($condition:expr, $message:literal $(,)?) => {
        $crate::assume($condition)
    };
}

macro_rules! arbitrary {
    ($($ty:ty)*) => { $(impl Arbitrary for $ty {})* };
}
arbitrary!(() bool char u8 u16 u32 u64 u128 usize i8 i16 i32 i64 i128 isize f32 f64);

macro_rules! nonzero {
    ($($ty:ty)*) => { $(impl Arbitrary for std::num::NonZero<$ty> {})* };
}
nonzero!(u8 u16 u32 u64 u128 usize i8 i16 i32 i64 i128 isize);

macro_rules! tuples {
    ($($name:ident)*) => { impl<$($name: Arbitrary),*> Arbitrary for ($($name,)*) {} };
}
tuples!(A);
tuples!(A B);
tuples!(A B C);
tuples!(A B C D);
tuples!(A B C D E);
tuples!(A B C D E F);

impl<T: Arbitrary, const N: usize> Arbitrary for [T; N] {}
impl<T: Arbitrary> Arbitrary for Option<T> {}
impl<T: Arbitrary, E: Arbitrary> Arbitrary for Result<T, E> {}

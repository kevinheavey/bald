//! A dependency of `callers`, with functions that depend on their call.
pub fn first<T: Copy, const N: usize>(xs: &[T; N]) -> T {
    xs[0]
}

/// Raw memory is refused, but what this calls is not.
pub fn raw<T: Copy>(x: &T) -> T {
    behind(unsafe { *std::ptr::from_ref(x) })
}

fn behind<T>(x: T) -> T {
    x
}

pub fn last<T: Copy>(xs: &[T]) -> Option<T> {
    xs.last().copied()
}

pub fn both<T: Copy>(f: impl Fn(T) -> T, x: T) -> T {
    f(twice(x))
}

fn twice<T: Copy>(x: T) -> T {
    x
}

/// Nothing calls it.
pub fn alone<T>(x: T) -> T {
    x
}

/// Only a function that no one calls does, so its type is not known.
pub fn unknown<T>(x: T) -> T {
    x
}

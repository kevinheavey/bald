//! Names for which no archive member is loaded, since a library before the
//! archive exports them.

/// The first input that exports each name other than weakly.
pub trait Firsts<N> {
    /// Enter an input for a name. The lower of two stays.
    fn enter(&mut self, name: N, input: usize);
}

/// Enter an input's exports, apart from those that are weak in it.
#[inline]
pub fn enter<N: Copy, F: Firsts<N>, I: Iterator<Item = N>, W: Fn(N) -> bool>(
    firsts: &mut F,
    names: I,
    weak: W,
    input: usize,
) {
    for name in names {
        if !weak(name) {
            firsts.enter(name, input);
        }
    }
}

/// Whether to enter the exports of a library that several inputs share.
/// `entered` is the first input that had no weak exports and entered them all.
#[inline]
pub fn again(entered: &mut usize, weak: bool, input: usize) -> bool {
    if weak {
        return true;
    }
    let new = input < *entered;
    if new {
        *entered = input;
    }
    new
}

/// Whether the first input that exports a name is among the libraries
/// `before` an archive.
#[inline]
pub fn hides(first: Option<usize>, before: Option<usize>) -> bool {
    match (first, before) {
        (Some(first), Some(before)) => first < before,
        _ => false,
    }
}

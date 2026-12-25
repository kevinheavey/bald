//! Which of several inputs comes first in a link.
//!
//! A link keeps the copy of the first input that has a COMDAT group. A patch reads the order of two inputs from the
//! command line or from a record, which need not have both. What it cannot tell it must not guess.
#[cfg(test)]
mod tests;

/// The order of two inputs is not told.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Unknown;

/// The first of `count` inputs, or 0 if there are none. `before` says whether the one input comes before the other.
pub fn first(count: usize, before: impl Fn(usize, usize) -> Option<bool>) -> Result<usize, Unknown> {
    let mut first = 0;
    let mut next = 1;
    while next < count {
        match before(next, first) {
            Some(true) => first = next,
            Some(false) => {}
            None => return Err(Unknown),
        }
        next += 1;
    }
    Ok(first)
}

/// Whether one of `count` inputs comes `before` a certain one. One that surely does decides, whatever is not told of the
/// others.
pub fn any_before(count: usize, before: impl Fn(usize) -> Option<bool>) -> Result<bool, Unknown> {
    let mut told = true;
    let mut next = 0;
    while next < count {
        match before(next) {
            Some(true) => return Ok(true),
            Some(false) => {}
            None => told = false,
        }
        next += 1;
    }
    if told { Ok(false) } else { Err(Unknown) }
}

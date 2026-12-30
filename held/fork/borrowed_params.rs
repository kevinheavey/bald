//@ [!lean] skip
//! Generic functions which receive mutable borrows. The caller has to learn what
//! the borrows contain in the end, so each function returns that too.
pub enum Error {
    Missing(u32),
}

pub trait Context<T> {
    fn context(self, code: u32) -> Result<T, Error>;
}

impl<T> Context<T> for Option<T> {
    fn context(self, code: u32) -> Result<T, Error> {
        match self {
            Some(x) => Ok(x),
            None => Err(Error::Missing(code)),
        }
    }
}

/// The same function with and without a borrow.
pub fn clear(file: &mut [u8], at: Option<usize>) -> Result<(), Error> {
    let at = at.context(1)?;
    let byte = file.get_mut(at).context(2)?;
    *byte = 0;
    Ok(())
}

/// A range, with a write after the borrow has ended.
pub fn fill(file: &mut [u8], at: usize, x: u8) -> Result<u8, Error> {
    if at > 1000 {
        return Err(Error::Missing(3));
    }
    let part = file.get_mut(at..at + 2).context(4)?;
    part[0] = x;
    part[1] = x ^ 0xff;
    file[0] ^= 1;
    Ok(file[at])
}

fn choose<T>(first: bool, a: T, b: T) -> T {
    if first { a } else { b }
}

/// Passes its parameter on to another generic function.
fn choose_if<T>(x: u32, a: T, b: T) -> T {
    choose(x > 7, a, b)
}

/// The function gives one of the borrows back and drops the other.
pub fn write_one(x: u32, a: &mut u32, b: &mut u32) {
    *choose_if(x, a, b) = x;
}

fn swapped<A, B>(a: A, b: B) -> (B, A) {
    (b, a)
}

/// Only the second parameter is a borrow.
pub fn write_second(x: u32, b: &mut u32) -> u32 {
    let (b, x) = swapped(x, b);
    *b ^= x;
    x
}

/// Both parameters are borrows.
pub fn write_both(a: &mut u32, b: &mut u32) {
    let (b, a) = swapped(a, b);
    *a = 5;
    *b = 6;
}

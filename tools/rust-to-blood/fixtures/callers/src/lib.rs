//! What refused functions, and those written out in their callers, call in another crate.
use callers_dep as dep;

pub fn refused(x: &u32) -> u32 {
    let y = unsafe { *std::ptr::from_ref(x) };
    y + dep::first(&[1u32, 2]) + dep::raw(x) + dep::both(|x| x + 1, y)
}

pub struct Bytes(Vec<u8>);

impl Bytes {
    pub fn lends(&mut self) -> &mut [u8] {
        let n = usize::from(dep::last(&self.0).unwrap_or(0));
        &mut self.0[n..]
    }
}

pub fn generic<T>(x: T) -> T {
    dep::unknown(x)
}

#[test]
fn one() {
    assert_eq!(1 + 1, 2);
}

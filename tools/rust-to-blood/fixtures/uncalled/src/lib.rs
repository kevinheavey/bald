//! Functions that can only be translated with a caller, and have none, are reported.
pub fn generic<T: Copy>(x: T) -> T {
    x
}

pub fn takes_closure(f: impl Fn(u8) -> u8) -> u8 {
    f(1)
}

pub struct Bytes(Vec<u8>);

impl Bytes {
    pub fn lends(&mut self) -> &mut [u8] {
        &mut self.0
    }
}

const fn double<const N: usize>(xs: [u8; N]) -> [u8; N] {
    let mut out = [0; N];
    let mut i = 0;
    while i < N {
        out[i] = xs[i] * 2;
        i += 1;
    }
    out
}

/// The compiler runs `double`, so that is not reported.
pub const EVEN: [u8; 2] = double([1, 2]);

#[test]
fn constant() {
    assert_eq!(EVEN, [2, 4]);
}

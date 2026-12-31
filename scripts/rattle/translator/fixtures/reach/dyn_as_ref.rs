// Distinct results make selecting the wrong marker bounds observable.
use core::convert::AsRef as Borrow;

pub trait Read {
    fn value(&self) -> u8;
    fn address(&self) -> usize;
}
impl Read for u8 {
    fn value(&self) -> u8 {
        *self
    }
    fn address(&self) -> usize {
        core::ptr::from_ref(self) as usize
    }
}

pub struct Pair(pub u8, pub u8);

impl Borrow<dyn Read + Send + Sync> for Pair {
    fn as_ref(&self) -> &(dyn Read + Send + Sync + 'static) {
        &self.0
    }
}

impl Borrow<dyn Read> for Pair {
    fn as_ref(&self) -> &(dyn Read + 'static) {
        &self.1
    }
}

#[inline(never)]
pub fn simple(p: &Pair) -> &(dyn Read + 'static) {
    p.as_ref()
}

#[inline(never)]
pub fn portable(p: &Pair) -> &(dyn Read + Send + Sync + 'static) {
    p.as_ref()
}

#[cfg(test)]
mod client {
    use super::{Pair, Read, portable, simple};

    #[test]
    fn choose_view() {
        assert_eq!(core::mem::size_of::<Pair>(), 2);
        for i in 0u8..=255 {
            let pair = Pair(i, !i);
            let shared: &(dyn Read + 'static) = pair.as_ref();
            let transferable: &(dyn Read + Send + Sync + 'static) = pair.as_ref();
            assert_eq!(shared.value(), !i);
            assert_eq!(transferable.value(), i);
            assert_eq!(simple(&pair).address(), core::ptr::from_ref(&pair.1) as usize);
            assert_eq!(portable(&pair).address(), core::ptr::from_ref(&pair.0) as usize);
        }
    }
}

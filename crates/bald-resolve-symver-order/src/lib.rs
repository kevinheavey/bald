//! Which of two definitions of one name comes first in a link.

// A file alone cannot order two spellings in the same object.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct SymbolPosition(pub std::num::NonZeroUsize, pub usize);
impl SymbolPosition {
    #[inline]
    pub fn new(file: usize, symbol: usize) -> Self {
        Self(std::num::NonZeroUsize::new(file + 1).unwrap(), symbol)
    }
}
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum Precedence {
    File(SymbolPosition),
    Common,
}
const _: () = assert!(size_of::<Precedence>() == size_of::<(usize, usize)>());

#[test]
fn common_sorts_after_every_real_symbol() {
    let at = |f, s| Precedence::File(SymbolPosition::new(f, s));
    assert!(at(0, 1) < at(0, 2) && at(0, 2) < at(1, 0) && at(1, 0) < Precedence::Common);
}

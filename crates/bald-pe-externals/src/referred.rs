//! The symbols that live sections refer to, noted as /OPT:REF reads their
//! relocations: many times as many as symbols, so later passes that only ask
//! which symbols they name need not read them again.

use std::sync::atomic::{AtomicU8, Ordering::Relaxed};

/// By object, a bit for each of its symbols. Folded sections count as live.
#[derive(Debug, Default)]
pub struct Referred(Vec<Box<[AtomicU8]>>);

impl Referred {
    /// Nothing yet, of objects with as many symbols as `counts` says.
    pub fn new(par: &bald_par::Par, objects: usize, count: impl Fn(usize) -> usize + Sync) -> Self {
        use rayon::iter::ParallelIterator as _;
        let row = |object: usize| (0..count(object).div_ceil(8)).map(|_| AtomicU8::new(0)).collect();
        Self(par.into_iter(0..objects).map(row).collect())
    }

    /// The bits of `object`'s symbols.
    #[inline]
    pub fn of(&self, object: usize) -> &[AtomicU8] {
        &self.0[object]
    }

    pub fn has(&self, object: usize, symbol: usize) -> bool {
        self.0[object].get(symbol / 8).is_some_and(|bits| bits.load(Relaxed) & (1 << (symbol % 8)) != 0)
    }

    /// The indices of `object`'s symbols that are referred to, ascending.
    pub fn symbols(&self, object: usize) -> impl Iterator<Item = usize> + '_ {
        self.0[object].iter().enumerate().flat_map(|(at, bits)| {
            let bits = bits.load(Relaxed);
            (0..8).filter(move |bit| bits & (1 << bit) != 0).map(move |bit| at * 8 + bit)
        })
    }
}

/// Note a reference to `symbol` in the bits of its object, if it has it.
#[inline]
pub fn note(bits: &[AtomicU8], symbol: usize) {
    if let Some(bits) = bits.get(symbol / 8) {
        let bit = 1 << (symbol % 8);
        // Most are repeats: do not take the line for those.
        if bits.load(Relaxed) & bit == 0 {
            bits.fetch_or(bit, Relaxed);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{Referred, note};

    #[test]
    fn notes_are_kept_by_object_and_symbol() {
        let referred = bald_test_support_par::par(|par| Referred::new(par, 3, |object| object * 9));
        for symbol in [0, 8, 3, 8, 100] {
            note(referred.of(1), symbol);
        }
        note(referred.of(0), 0);
        assert!(referred.symbols(1).eq([0, 3, 8]));
        assert!(referred.symbols(0).chain(referred.symbols(2)).next().is_none());
        assert!(referred.has(1, 3) && !referred.has(1, 4) && !referred.has(2, 3) && !referred.has(0, 0));
    }
}

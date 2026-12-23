//! Program headers reserved across the passes of a script layout.

/// A header count the layout and its own header table size decide together.
/// `. = ALIGN(32)` behind the headers can pad or not with the table's size,
/// and so make or drop a LOAD (or the RELRO header beside it) every other
/// pass. A count seen to flip keeps room for the larger one.
#[derive(Default)]
pub struct Reserve {
    requested: Option<u64>,
    floor: u64,
}

impl Reserve {
    /// Is a table with room for `requested` headers right for `actual` ones?
    pub fn covers(&self, requested: u64, actual: u64) -> bool {
        actual == requested || self.floor != 0 && actual <= requested
    }

    /// The count to reserve after a pass with `requested` made `actual`.
    #[must_use]
    pub fn next(&mut self, requested: u64, actual: u64) -> u64 {
        if self.requested == Some(actual) && actual != requested {
            self.floor = self.floor.max(requested).max(actual);
        }
        self.requested = Some(requested);
        actual.max(self.floor)
    }
}

#[cfg(test)]
mod tests {
    use super::Reserve;

    #[test]
    fn a_count_that_flips_back_keeps_the_larger_reserve() {
        let mut reserve = Reserve::default();
        assert_eq!(reserve.next(8, 2), 2);
        assert_eq!(reserve.next(2, 1), 1);
        assert!(!reserve.covers(2, 1));
        assert_eq!(reserve.next(1, 2), 2);
        assert!(reserve.covers(2, 1));
        assert!(!reserve.covers(2, 3));
        assert_eq!(reserve.next(2, 1), 2);
    }
}

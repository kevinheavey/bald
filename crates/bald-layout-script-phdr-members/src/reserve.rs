//! Program headers reserved across the passes of a script layout.

/// A header count the layout and its own header table size decide together.
/// `. = ALIGN(32)` behind the headers can pad or not with the table's size,
/// and so make or drop a LOAD (or the RELRO header beside it) every other
/// pass. A count seen to flip keeps room for the larger one.
#[derive(Default)]
struct Reserve {
    requested: Option<u64>,
    floor: u64,
}

impl Reserve {
    /// Is a table with room for `requested` headers right for `actual` ones?
    fn covers(&self, requested: u64, actual: u64) -> bool {
        actual == requested || self.floor != 0 && actual <= requested
    }

    /// The count to reserve after a pass with `requested` made `actual`.
    fn next(&mut self, requested: u64, actual: u64) -> u64 {
        if self.requested == Some(actual) && actual != requested {
            self.floor = self.floor.max(requested).max(actual);
        }
        self.requested = Some(requested);
        actual.max(self.floor)
    }
}

/// The program headers that a pass of the layout made.
pub struct Made {
    pub loads: u64,
    /// The headers that are no LOADs.
    pub extras: u64,
    /// Those of a `PHDRS` command.
    pub declared: Option<u64>,
    /// The PT_PHDR and header LOAD that LLD made room for and drops.
    pub dropped: u64,
}

/// The program headers that the next pass leaves room for.
pub struct HeaderRoom {
    lld: bool,
    pub declared: Option<u64>,
    pub loads: u64,
    pub extras: u64,
    dropped: u64,
    /// LLD sizes the header table from the LOADs it predicts. When script addresses
    /// split more LOADs, it must still hold every header.
    floor: u64,
    load_reserve: Reserve,
    extra_reserve: Reserve,
}

impl HeaderRoom {
    pub fn new(lld: bool, declared: Option<u64>, loads: u64, extras: u64) -> Self {
        let (load_reserve, extra_reserve) = (Reserve::default(), Reserve::default());
        Self { lld, declared, loads, extras, dropped: 0, floor: 0, load_reserve, extra_reserve }
    }

    /// The headers that an image can have after this pass.
    fn count(&self) -> u64 {
        self.declared.unwrap_or(self.loads + self.extras)
    }

    /// The rows of the table that this pass lays out. LLD predicts them for a paged image.
    pub fn table(&self, predicted: Option<u64>) -> u64 {
        predicted.unwrap_or(self.count() + self.dropped).max(self.floor)
    }

    fn needed(&self, made: &Made) -> u64 {
        (made.loads + made.extras).min(self.count())
    }

    fn short(&self, table: u64, made: &Made) -> bool {
        self.lld && self.declared.is_none() && table < self.needed(made)
    }

    /// Is a table of `table` rows right for the headers that the pass made?
    pub fn settled(&self, table: u64, made: &Made) -> bool {
        !self.short(table, made)
            && made.dropped == self.dropped
            && made.declared == self.declared
            && self.extra_reserve.covers(self.extras, made.extras)
            && (self.declared.is_some() || self.load_reserve.covers(self.loads, made.loads))
    }

    /// The headers of the image. No more than the table has rows.
    pub fn rows(&self, table: u64) -> u64 {
        self.count().min(table)
    }

    /// Room for the pass after one that did not settle.
    pub fn advance(&mut self, table: u64, made: &Made) {
        if self.short(table, made) {
            self.floor = self.needed(made);
        }
        self.dropped = made.dropped;
        self.declared = made.declared;
        self.extras = self.extra_reserve.next(self.extras, made.extras);
        self.loads = self.load_reserve.next(self.loads, made.loads);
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

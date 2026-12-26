use std::cell::Cell;
use std::sync::atomic::{AtomicUsize, Ordering};

/// Where a consumer's items are among those of all, for one that keeps the
/// first failure: only the consumers after a failure stop. As in
/// `find_first`, each split halves an imaginary range; once it is empty both
/// halves go on to their end, and the reducer takes the left one's failure.
pub(crate) struct Place<'f> {
    lower: Cell<usize>,
    upper: usize,
    /// The lowest place that failed.
    failed: &'f AtomicUsize,
}

impl<'f> Place<'f> {
    /// The place of all items. `failed` is `usize::MAX`.
    pub(crate) fn whole(failed: &'f AtomicUsize) -> Self {
        Place { lower: Cell::new(0), upper: usize::MAX, failed }
    }

    pub(crate) fn split_off_left(&self) -> Self {
        let lower = self.lower.get();
        let middle = lower + (self.upper - lower) / 2;
        self.lower.set(middle);
        Place { lower: Cell::new(lower), upper: middle, failed: self.failed }
    }

    pub(crate) fn fail(&self) {
        self.failed.fetch_min(self.lower.get(), Ordering::Relaxed);
    }

    /// Whether an item before these failed.
    #[inline]
    pub(crate) fn passed(&self) -> bool {
        self.failed.load(Ordering::Relaxed) < self.lower.get()
    }
}

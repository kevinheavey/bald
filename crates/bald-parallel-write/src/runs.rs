#![forbid(unsafe_code)]

//! Ordered parallel collection of runs with known output boundaries.
//! Splits happen between runs. Rayon owns the allocation and drops any
//! initialized elements on unwind, including when a run is the wrong size.
use rayon::iter::plumbing::{Consumer, Folder, UnindexedConsumer};
use rayon::prelude::*;

/// Collect directly into one allocation. `offset(i)` is the number of
/// elements before run `i`, including the final boundary at `runs.len()`.
pub fn collect<T: Send, I, F: Fn(usize) -> usize + Sync>(runs: I, offset: F) -> Vec<T>
where
    I: IndexedParallelIterator<Item: ExactSizeIterator<Item = T>>,
{
    ordered(runs, &offset).collect()
}

/// The same ordered runs for consumers such as `unzip` and `par_extend`.
/// Each input iterator must contain exactly the elements between consecutive
/// boundaries. Rayon checks the lengths and owns all output allocations.
pub fn ordered<T: Send, I, F: Fn(usize) -> usize + Sync>(runs: I, offset: &F) -> impl ParallelIterator<Item = T>
where
    I: IndexedParallelIterator<Item: ExactSizeIterator<Item = T>>,
{
    assert_eq!(offset(0), 0);
    Runs { runs, offset }
}

/// Append ordered runs to `out`, whose allocation grows once.
#[inline]
pub fn extend<T: Send, I, F: Fn(usize) -> usize + Sync>(par: &bald_par::Par, out: &mut Vec<T>, runs: I, offset: F)
where
    I: IndexedParallelIterator<Item: ExactSizeIterator<Item = T>>,
{
    par.extend(out, ordered(runs, &offset));
}

struct Runs<'a, I, F> {
    runs: I,
    offset: &'a F,
}

impl<T: Send, I, F: Fn(usize) -> usize + Sync> ParallelIterator for Runs<'_, I, F>
where
    I: IndexedParallelIterator<Item: ExactSizeIterator<Item = T>>,
{
    type Item = T;

    fn opt_len(&self) -> Option<usize> {
        Some((self.offset)(self.runs.len()))
    }

    fn drive_unindexed<C: UnindexedConsumer<T>>(self, consumer: C) -> C::Result {
        // opt_len promises exact, indexed splits even though runs differ
        // in size. Drive the source as indexed and translate each split.
        self.runs.drive(ByRun { inner: consumer, offset: self.offset, first: 0 })
    }
}

struct ByRun<'a, C, F> {
    inner: C,
    offset: &'a F,
    first: usize,
}

impl<'a, C, F: Fn(usize) -> usize + Sync, R: ExactSizeIterator> Consumer<R> for ByRun<'a, C, F>
where
    C: Consumer<R::Item>,
{
    type Result = C::Result;
    type Reducer = C::Reducer;
    type Folder = ByRun<'a, C::Folder, F>;

    fn split_at(self, index: usize) -> (Self, Self, Self::Reducer) {
        let Self { inner, offset, first } = self;
        let mid = first + index;
        let count = offset(mid).checked_sub(offset(first)).expect("decreasing run boundary");
        let (left, right, reducer) = inner.split_at(count);
        (Self { inner: left, offset, first }, Self { inner: right, offset, first: mid }, reducer)
    }

    fn into_folder(self) -> Self::Folder {
        ByRun { inner: self.inner.into_folder(), first: self.first, offset: self.offset }
    }

    fn full(&self) -> bool {
        self.inner.full()
    }
}

impl<C, F: Fn(usize) -> usize, R: ExactSizeIterator> Folder<R> for ByRun<'_, C, F>
where
    C: Folder<R::Item>,
{
    type Result = C::Result;

    fn consume(self, run: R) -> Self {
        let Self { inner, offset, first } = self;
        assert_eq!(offset(first + 1).checked_sub(offset(first)), Some(run.len()), "wrong run length");
        Self { inner: inner.consume_iter(run), first: first + 1, offset }
    }

    fn complete(self) -> Self::Result {
        self.inner.complete()
    }

    fn full(&self) -> bool {
        self.inner.full()
    }
}

use super::first::Place;
use super::plumbing::*;
use super::ParallelIterator;
use super::Try;

use std::ops::ControlFlow::{self, Break, Continue};
use std::sync::atomic::AtomicUsize;

pub(super) fn try_reduce<PI, R, ID, T>(pi: PI, identity: ID, reduce_op: R) -> T
where
    PI: ParallelIterator<Item = T>,
    R: Fn(T::Output, T::Output) -> T + Sync,
    ID: Fn() -> T::Output + Sync,
    T: Try + Send,
{
    let failed = AtomicUsize::new(usize::MAX);
    let consumer = TryReduceConsumer { identity: &identity, reduce_op: &reduce_op, place: Place::whole(&failed) };
    pi.drive_unindexed(consumer)
}

struct TryReduceConsumer<'r, R, ID> {
    identity: &'r ID,
    reduce_op: &'r R,
    place: Place<'r>,
}

impl<'r, R, ID, T> Consumer<T> for TryReduceConsumer<'r, R, ID>
where
    R: Fn(T::Output, T::Output) -> T + Sync,
    ID: Fn() -> T::Output + Sync,
    T: Try + Send,
{
    type Folder = TryReduceFolder<'r, R, T>;
    type Reducer = TryReducer<'r, R>;
    type Result = T;

    fn split_at(self, _index: usize) -> (Self, Self, Self::Reducer) {
        let reducer = TryReducer { reduce_op: self.reduce_op };
        (self.split_off_left(), self, reducer)
    }

    fn into_folder(self) -> Self::Folder {
        TryReduceFolder { reduce_op: self.reduce_op, control: Continue((self.identity)()), place: self.place }
    }

    fn full(&self) -> bool {
        self.place.passed()
    }
}

impl<'r, R, ID, T> UnindexedConsumer<T> for TryReduceConsumer<'r, R, ID>
where
    R: Fn(T::Output, T::Output) -> T + Sync,
    ID: Fn() -> T::Output + Sync,
    T: Try + Send,
{
    fn split_off_left(&self) -> Self {
        TryReduceConsumer { place: self.place.split_off_left(), ..*self }
    }

    fn to_reducer(&self) -> Self::Reducer {
        TryReducer { reduce_op: self.reduce_op }
    }
}

struct TryReducer<'r, R> {
    reduce_op: &'r R,
}

impl<'r, R, T> Reducer<T> for TryReducer<'r, R>
where
    R: Fn(T::Output, T::Output) -> T + Sync,
    T: Try,
{
    fn reduce(self, left: T, right: T) -> T {
        match (left.branch(), right.branch()) {
            (Continue(left), Continue(right)) => (self.reduce_op)(left, right),
            (Break(r), _) | (_, Break(r)) => T::from_residual(r),
        }
    }
}

struct TryReduceFolder<'r, R, T: Try> {
    reduce_op: &'r R,
    control: ControlFlow<T::Residual, T::Output>,
    place: Place<'r>,
}

impl<'r, R, T> Folder<T> for TryReduceFolder<'r, R, T>
where
    R: Fn(T::Output, T::Output) -> T,
    T: Try,
{
    type Result = T;

    fn consume(mut self, item: T) -> Self {
        let reduce_op = self.reduce_op;
        self.control = match (self.control, item.branch()) {
            (Continue(left), Continue(right)) => reduce_op(left, right).branch(),
            (control @ Break(_), _) | (_, control @ Break(_)) => control,
        };
        if let Break(_) = self.control {
            self.place.fail();
        }
        self
    }

    fn complete(self) -> T {
        match self.control {
            Continue(c) => T::from_output(c),
            Break(r) => T::from_residual(r),
        }
    }

    fn full(&self) -> bool {
        match self.control {
            Break(_) => true,
            _ => self.place.passed(),
        }
    }
}

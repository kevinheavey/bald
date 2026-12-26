//! Parallel iterator types for [results]
//!
//! You will rarely need to interact with this module directly unless you need
//! to name one of the iterator types.
//!
//! [results]: std::result

use crate::iter::plumbing::*;
use crate::iter::*;
use std::sync::atomic::AtomicUsize;

use crate::iter::first::Place;
use crate::option;

/// Parallel iterator over a result
#[derive(Debug, Clone)]
pub struct IntoIter<T> {
    inner: option::IntoIter<T>,
}

impl<T: Send, E> IntoParallelIterator for Result<T, E> {
    type Item = T;
    type Iter = IntoIter<T>;

    fn into_par_iter(self) -> Self::Iter {
        IntoIter { inner: self.ok().into_par_iter() }
    }
}

delegate_indexed_iterator! {
    IntoIter<T> => T,
    impl<T: Send>
}

/// Parallel iterator over an immutable reference to a result
#[derive(Debug)]
pub struct Iter<'a, T> {
    inner: option::IntoIter<&'a T>,
}

impl<T> Clone for Iter<'_, T> {
    fn clone(&self) -> Self {
        Iter { inner: self.inner.clone() }
    }
}

impl<'a, T: Sync, E> IntoParallelIterator for &'a Result<T, E> {
    type Item = &'a T;
    type Iter = Iter<'a, T>;

    fn into_par_iter(self) -> Self::Iter {
        Iter { inner: self.as_ref().ok().into_par_iter() }
    }
}

delegate_indexed_iterator! {
    Iter<'a, T> => &'a T,
    impl<'a, T: Sync>
}

/// Parallel iterator over a mutable reference to a result
#[derive(Debug)]
pub struct IterMut<'a, T> {
    inner: option::IntoIter<&'a mut T>,
}

impl<'a, T: Send, E> IntoParallelIterator for &'a mut Result<T, E> {
    type Item = &'a mut T;
    type Iter = IterMut<'a, T>;

    fn into_par_iter(self) -> Self::Iter {
        IterMut { inner: self.as_mut().ok().into_par_iter() }
    }
}

delegate_indexed_iterator! {
    IterMut<'a, T> => &'a mut T,
    impl<'a, T: Send>
}

/// Collect an arbitrary `Result`-wrapped collection.
///
/// If any item is `Err`, then all previous `Ok` items collected are
/// discarded, and it returns the first error in the order of the items.
impl<C, T, E> FromParallelIterator<Result<T, E>> for Result<C, E>
where
    C: FromParallelIterator<T>,
    T: Send,
    E: Send,
{
    fn from_par_iter<I>(par_iter: I) -> Self
    where
        I: IntoParallelIterator<Item = Result<T, E>>,
    {
        let mut error = None;
        let collection = UntilError { base: par_iter.into_par_iter(), error: &mut error }.collect();
        match error {
            Some(error) => Err(error),
            None => Ok(collection),
        }
    }
}

/// The `Ok` items, of which all before the first error are taken. That error
/// is stored in `error`.
struct UntilError<'e, I, E> {
    base: I,
    error: &'e mut Option<E>,
}

impl<I, T, E> ParallelIterator for UntilError<'_, I, E>
where
    I: ParallelIterator<Item = Result<T, E>>,
    T: Send,
    E: Send,
{
    type Item = T;

    fn drive_unindexed<C>(self, consumer: C) -> C::Result
    where
        C: UnindexedConsumer<T>,
    {
        let failed = AtomicUsize::new(usize::MAX);
        let consumer = UntilErrorConsumer { base: consumer, place: Place::whole(&failed) };
        let (result, error) = self.base.drive_unindexed(consumer);
        *self.error = error;
        result
    }
}

struct UntilErrorConsumer<'f, C> {
    base: C,
    place: Place<'f>,
}

impl<'f, T, E, C> Consumer<Result<T, E>> for UntilErrorConsumer<'f, C>
where
    C: Consumer<T>,
    E: Send,
{
    type Folder = UntilErrorFolder<'f, C::Folder, E>;
    type Reducer = UntilErrorReducer<C::Reducer>;
    type Result = (C::Result, Option<E>);

    fn split_at(self, index: usize) -> (Self, Self, Self::Reducer) {
        let left = self.place.split_off_left();
        let (base, right, reducer) = self.base.split_at(index);
        (
            UntilErrorConsumer { base, place: left },
            UntilErrorConsumer { base: right, place: self.place },
            UntilErrorReducer(reducer),
        )
    }

    fn into_folder(self) -> Self::Folder {
        UntilErrorFolder { base: self.base.into_folder(), place: self.place, error: None }
    }

    fn full(&self) -> bool {
        self.place.passed() || self.base.full()
    }
}

impl<'f, T, E, C> UnindexedConsumer<Result<T, E>> for UntilErrorConsumer<'f, C>
where
    C: UnindexedConsumer<T>,
    E: Send,
{
    fn split_off_left(&self) -> Self {
        UntilErrorConsumer { base: self.base.split_off_left(), place: self.place.split_off_left() }
    }

    fn to_reducer(&self) -> Self::Reducer {
        UntilErrorReducer(self.base.to_reducer())
    }
}

struct UntilErrorReducer<R>(R);

impl<T, E, R: Reducer<T>> Reducer<(T, Option<E>)> for UntilErrorReducer<R> {
    fn reduce(self, left: (T, Option<E>), right: (T, Option<E>)) -> (T, Option<E>) {
        (self.0.reduce(left.0, right.0), left.1.or(right.1))
    }
}

struct UntilErrorFolder<'f, F, E> {
    base: F,
    place: Place<'f>,
    error: Option<E>,
}

impl<'f, T, E, F: Folder<T>> Folder<Result<T, E>> for UntilErrorFolder<'f, F, E> {
    type Result = (F::Result, Option<E>);

    fn consume(mut self, item: Result<T, E>) -> Self {
        match item {
            Ok(item) => self.base = self.base.consume(item),
            Err(error) => {
                self.place.fail();
                self.error.get_or_insert(error);
            }
        }
        self
    }

    fn consume_iter<I>(mut self, iter: I) -> Self
    where
        I: IntoIterator<Item = Result<T, E>>,
    {
        let (place, found) = (&self.place, &mut self.error);
        let ok = iter.into_iter().map_while(|item| match item {
            Ok(item) => (!place.passed()).then_some(item),
            Err(error) => {
                place.fail();
                found.get_or_insert(error);
                None
            }
        });
        self.base = self.base.consume_iter(ok);
        self
    }

    fn complete(self) -> Self::Result {
        (self.base.complete(), self.error)
    }

    fn full(&self) -> bool {
        self.error.is_some() || self.place.passed() || self.base.full()
    }
}

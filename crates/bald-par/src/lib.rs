//! Parallel work and blocking, kept apart by the type checker.
//!
//! A Rayon worker that waits inside `join` runs other queued jobs. If it
//! waits while holding something other threads block on (an initializing
//! `OnceLock`, a `Mutex`), a job that blocks on the same thing never returns,
//! and neither does the worker: the link hangs at 0% CPU
//! (`bald-dso-definitions` did, linking against libstdc++).
//!
//! So parallel work needs a [`Par`], and blocking forbids one:
//!
//! - Every parallel operation is a method of `Par` ([`Par::iter`],
//!   [`Par::join`], [`Par::scope`], ...). Code that reaches one, at any
//!   depth, takes `par: &Par`.
//! - `Par` is neither `Send` nor `Sync`, and neither is `&Par`. The closures
//!   Rayon runs on other workers must be `Send`, so none captures a `Par`;
//!   one that needs nested parallel work gets a fresh one as an argument
//!   ([`ParIteratorExt::map_par`], the `join` and `scope` closures).
//! - What others block on takes only `Send` closures: [`Once`] and [`Lazy`]
//!   initializers, [`Mutex::with`]. None can capture a `Par`, so none can
//!   start parallel work.
//! - The workspace's clippy configuration bans the ways around this: Rayon's
//!   own entry points and the `std::sync` locks. A root `Par`
//!   ([`Par::enter`], [`Par::install`]) is banned too except where a link,
//!   a pool or a test starts, each marked where it is allowed.
//!
//! A root inside a blocking section, and any parallel work that reaches one
//! some other way, still fails at run time: blocking sections here open a
//! `rayon::BlockingSection`, in which Rayon's `join`, `scope` and `install`
//! panic before queuing anything.
//!
//! A cell whose readers never wait, [`RaceOnce`], may be built in parallel:
//! overlapping callers each build it and the first stored value wins.
//!
//! ```compile_fail
//! # use bald_par::{Once, Par};
//! // The shape that hung: a parallel fill inside a once-cell initializer.
//! fn fill(cell: &Once<Vec<u32>>, par: &Par, items: &[u32]) -> usize {
//!     use rayon::prelude::*;
//!     cell.get_or_init(|| par.iter(items).map(|x| x * 2).collect()).len()
//! }
//! ```
//!
//! ```compile_fail
//! # use bald_par::{Mutex, Par};
//! // A lock held across parallel work.
//! fn sum(lock: &Mutex<u32>, par: &Par, items: &[u32]) {
//!     use rayon::prelude::*;
//!     lock.with(|total| *total += par.iter(items).sum::<u32>());
//! }
//! ```
#![allow(clippy::disallowed_methods, clippy::disallowed_types, reason = "this crate is the one way in")]

use rayon::iter::{
    IntoParallelIterator, IntoParallelRefIterator, IntoParallelRefMutIterator, ParallelBridge, ParallelExtend,
    ParallelIterator,
};
use rayon::slice::{ParallelSlice, ParallelSliceMut};
use std::marker::PhantomData;

/// Permission to start parallel work. Zero-sized; neither it nor a
/// reference to it is `Send` or `Sync`.
pub struct Par {
    _thread: PhantomData<*const ()>,
}

impl Par {
    #[inline]
    fn new() -> Self {
        Par { _thread: PhantomData }
    }

    /// Run `f` with a root `Par`: where a link, a pool or a test starts.
    /// Banned elsewhere by the workspace's clippy configuration. Panics in a
    /// blocking section.
    #[track_caller]
    #[inline]
    pub fn enter<R>(f: impl FnOnce(&Par) -> R + Send) -> R {
        check_not_blocking();
        f(&Par::new())
    }

    /// `f` on `pool`, with a root `Par` there (`ThreadPool::install`).
    #[track_caller]
    #[inline]
    pub fn install<R: Send>(pool: &rayon::ThreadPool, f: impl FnOnce(&Par) -> R + Send) -> R {
        check_not_blocking();
        pool.install(|| f(&Par::new()))
    }

    /// `f` on every worker of `pool` (`ThreadPool::broadcast`).
    #[track_caller]
    #[inline]
    pub fn broadcast<R: Send>(
        pool: &rayon::ThreadPool,
        f: impl Fn(&Par, rayon::BroadcastContext<'_>) -> R + Sync,
    ) -> Vec<R> {
        check_not_blocking();
        pool.broadcast(|context| f(&Par::new(), context))
    }

    /// `f` later, on some worker of `pool` (`ThreadPool::spawn`).
    #[track_caller]
    #[inline]
    pub fn spawn_on(pool: &rayon::ThreadPool, f: impl FnOnce(&Par) + Send + 'static) {
        pool.spawn(move || f(&Par::new()));
    }

    // Parallel iterators. Their closures run on other workers: they must be
    // `Send`/`Sync`, so they cannot capture this `Par`; those that need one
    // take it from `ParIteratorExt`.

    /// `x.par_iter()`.
    #[inline]
    pub fn iter<'data, T: IntoParallelRefIterator<'data> + ?Sized>(&self, x: &'data T) -> T::Iter {
        x.par_iter()
    }

    /// `x.par_iter_mut()`.
    #[inline]
    pub fn iter_mut<'data, T: IntoParallelRefMutIterator<'data> + ?Sized>(&self, x: &'data mut T) -> T::Iter {
        x.par_iter_mut()
    }

    /// `x.into_par_iter()`.
    #[inline]
    pub fn into_iter<T: IntoParallelIterator>(&self, x: T) -> T::Iter {
        x.into_par_iter()
    }

    /// `iter.par_bridge()`.
    #[inline]
    pub fn bridge<I>(&self, iter: I) -> rayon::iter::IterBridge<I>
    where
        I: Iterator + Send,
        I::Item: Send,
    {
        iter.par_bridge()
    }

    /// `collection.par_extend(items)`.
    #[inline]
    pub fn extend<T: Send, C: ParallelExtend<T>, I: IntoParallelIterator<Item = T>>(
        &self,
        collection: &mut C,
        items: I,
    ) {
        collection.par_extend(items);
    }

    /// `x.par_chunks(size)`.
    #[inline]
    pub fn chunks<'data, T: Sync>(&self, x: &'data [T], size: usize) -> rayon::slice::Chunks<'data, T> {
        x.par_chunks(size)
    }

    /// `x.par_chunks_exact(size)`.
    #[inline]
    pub fn chunks_exact<'data, T: Sync>(&self, x: &'data [T], size: usize) -> rayon::slice::ChunksExact<'data, T> {
        x.par_chunks_exact(size)
    }

    /// `x.par_chunks_mut(size)`.
    #[inline]
    pub fn chunks_mut<'data, T: Send>(&self, x: &'data mut [T], size: usize) -> rayon::slice::ChunksMut<'data, T> {
        x.par_chunks_mut(size)
    }

    /// `x.par_chunks_exact_mut(size)`.
    #[inline]
    pub fn chunks_exact_mut<'data, T: Send>(
        &self,
        x: &'data mut [T],
        size: usize,
    ) -> rayon::slice::ChunksExactMut<'data, T> {
        x.par_chunks_exact_mut(size)
    }

    /// `x.par_chunk_by_mut(pred)`.
    #[inline]
    pub fn chunk_by_mut<'data, T: Send, F: Fn(&T, &T) -> bool + Send + Sync>(
        &self,
        x: &'data mut [T],
        pred: F,
    ) -> rayon::slice::ChunkByMut<'data, T, F> {
        x.par_chunk_by_mut(pred)
    }

    /// `x.par_windows(size)`.
    #[inline]
    pub fn windows<'data, T: Sync>(&self, x: &'data [T], size: usize) -> rayon::slice::Windows<'data, T> {
        x.par_windows(size)
    }

    // Sorts.

    #[inline]
    pub fn sort<T: Ord + Send>(&self, x: &mut [T]) {
        x.par_sort();
    }

    #[inline]
    pub fn sort_by<T: Send>(&self, x: &mut [T], compare: impl Fn(&T, &T) -> std::cmp::Ordering + Sync) {
        x.par_sort_by(compare);
    }

    #[inline]
    pub fn sort_by_key<T: Send, K: Ord>(&self, x: &mut [T], key: impl Fn(&T) -> K + Sync) {
        x.par_sort_by_key(key);
    }

    #[inline]
    pub fn sort_by_cached_key<T: Send, K: Ord + Send>(&self, x: &mut [T], key: impl Fn(&T) -> K + Sync) {
        x.par_sort_by_cached_key(key);
    }

    #[inline]
    pub fn sort_unstable<T: Ord + Send>(&self, x: &mut [T]) {
        x.par_sort_unstable();
    }

    #[inline]
    pub fn sort_unstable_by<T: Send>(&self, x: &mut [T], compare: impl Fn(&T, &T) -> std::cmp::Ordering + Sync) {
        x.par_sort_unstable_by(compare);
    }

    #[inline]
    pub fn sort_unstable_by_key<T: Send, K: Ord>(&self, x: &mut [T], key: impl Fn(&T) -> K + Sync) {
        x.par_sort_unstable_by_key(key);
    }

    // Fork and join.

    /// `a` and `b`, potentially in parallel (`rayon::join`).
    #[inline]
    pub fn join<A: Send, B: Send>(&self, a: impl FnOnce(&Par) -> A + Send, b: impl FnOnce(&Par) -> B + Send) -> (A, B) {
        rayon::join(|| a(&Par::new()), || b(&Par::new()))
    }

    /// `rayon::join_context`.
    #[inline]
    pub fn join_context<A: Send, B: Send>(
        &self,
        a: impl FnOnce(&Par, rayon::FnContext) -> A + Send,
        b: impl FnOnce(&Par, rayon::FnContext) -> B + Send,
    ) -> (A, B) {
        rayon::join_context(|context| a(&Par::new(), context), |context| b(&Par::new(), context))
    }

    /// `rayon::scope`: `f` spawns tasks into the scope, which ends when all
    /// have.
    #[inline]
    pub fn scope<'scope, R: Send>(&self, f: impl FnOnce(&Par, &Scope<'scope>) -> R + Send) -> R {
        rayon::scope(|scope| f(&Par::new(), Scope::wrap(scope)))
    }

    /// `rayon::in_place_scope`: as `scope`, with `f` on this thread.
    #[inline]
    pub fn in_place_scope<'scope, R>(&self, f: impl FnOnce(&Par, &Scope<'scope>) -> R) -> R {
        rayon::in_place_scope(|scope| f(self, Scope::wrap(scope)))
    }

    /// `rayon::scope_fifo`.
    #[inline]
    pub fn scope_fifo<'scope, R: Send>(&self, f: impl FnOnce(&Par, &ScopeFifo<'scope>) -> R + Send) -> R {
        rayon::scope_fifo(|scope| f(&Par::new(), ScopeFifo::wrap(scope)))
    }

    /// `rayon::in_place_scope_fifo`.
    #[inline]
    pub fn in_place_scope_fifo<'scope, R>(&self, f: impl FnOnce(&Par, &ScopeFifo<'scope>) -> R) -> R {
        rayon::in_place_scope_fifo(|scope| f(self, ScopeFifo::wrap(scope)))
    }

    /// `f` on every worker of the current pool (`rayon::broadcast`).
    #[inline]
    pub fn broadcast_current<R: Send>(&self, f: impl Fn(&Par, rayon::BroadcastContext<'_>) -> R + Sync) -> Vec<R> {
        rayon::broadcast(|context| f(&Par::new(), context))
    }

    /// `pool.in_place_scope_fifo(f)`: a FIFO scope on `pool`, with `f` on
    /// this thread.
    #[inline]
    pub fn in_place_scope_fifo_in<'scope, R>(
        &self,
        pool: &rayon::ThreadPool,
        f: impl FnOnce(&Par, &ScopeFifo<'scope>) -> R,
    ) -> R {
        pool.in_place_scope_fifo(|scope| f(self, ScopeFifo::wrap(scope)))
    }

    /// `rayon::spawn`: `f` some time later, on some worker.
    #[inline]
    pub fn spawn(&self, f: impl FnOnce(&Par) + Send + 'static) {
        rayon::spawn(move || f(&Par::new()));
    }

    /// `rayon::yield_now`: run some other queued job, if any.
    #[inline]
    pub fn yield_now(&self) -> Option<rayon::Yield> {
        rayon::yield_now()
    }

    /// `rayon::yield_local`: run a job from this worker's own queue, if any.
    #[inline]
    pub fn yield_local(&self) -> Option<rayon::Yield> {
        rayon::yield_local()
    }

    /// `pool.install(f)` from inside parallel work: `f` on another pool.
    #[inline]
    pub fn install_in<R: Send>(&self, pool: &rayon::ThreadPool, f: impl FnOnce(&Par) -> R + Send) -> R {
        pool.install(|| f(&Par::new()))
    }
}

/// A `rayon::Scope` whose tasks get a `Par`.
#[repr(transparent)]
pub struct Scope<'scope>(rayon::Scope<'scope>);

impl<'scope> Scope<'scope> {
    fn wrap<'a>(scope: &'a rayon::Scope<'scope>) -> &'a Self {
        // SAFETY: `Scope` is a transparent wrapper.
        unsafe { &*std::ptr::from_ref(scope).cast::<Self>() }
    }

    /// Run `f` within the scope, some time before it ends.
    #[inline]
    pub fn spawn(&self, f: impl FnOnce(&Par, &Scope<'scope>) + Send + 'scope) {
        self.0.spawn(move |scope| f(&Par::new(), Scope::wrap(scope)));
    }
}

/// A `rayon::ScopeFifo` whose tasks get a `Par`.
#[repr(transparent)]
pub struct ScopeFifo<'scope>(rayon::ScopeFifo<'scope>);

impl<'scope> ScopeFifo<'scope> {
    fn wrap<'a>(scope: &'a rayon::ScopeFifo<'scope>) -> &'a Self {
        // SAFETY: `ScopeFifo` is a transparent wrapper.
        unsafe { &*std::ptr::from_ref(scope).cast::<Self>() }
    }

    #[inline]
    pub fn spawn_fifo(&self, f: impl FnOnce(&Par, &ScopeFifo<'scope>) + Send + 'scope) {
        self.0.spawn_fifo(move |scope| f(&Par::new(), ScopeFifo::wrap(scope)));
    }
}

/// Parallel-iterator adapters whose closures get a `Par`, for those that
/// start parallel work of their own.
pub trait ParIteratorExt: ParallelIterator {
    /// `map`, keeping the iterator indexed when it was (for `zip`,
    /// `enumerate` and positional `collect` after it).
    #[inline]
    fn map_par<R: Send>(
        self,
        f: impl Fn(&Par, Self::Item) -> R + Sync + Send,
    ) -> rayon::iter::Map<Self, impl Fn(Self::Item) -> R + Sync + Send> {
        self.map(move |item| f(&Par::new(), item))
    }

    /// `map_init`: per-split scratch from `init`, indexed when the
    /// iterator was.
    #[inline]
    fn map_init_par<T, R: Send, Init: Fn() -> T + Sync + Send>(
        self,
        init: Init,
        f: impl Fn(&Par, &mut T, Self::Item) -> R + Sync + Send,
    ) -> rayon::iter::MapInit<Self, Init, impl Fn(&mut T, Self::Item) -> R + Sync + Send> {
        self.map_init(init, move |state, item| f(&Par::new(), state, item))
    }

    #[inline]
    fn filter_map_par<R: Send>(
        self,
        f: impl Fn(&Par, Self::Item) -> Option<R> + Sync + Send,
    ) -> impl ParallelIterator<Item = R> {
        self.filter_map(move |item| f(&Par::new(), item))
    }

    #[inline]
    fn flat_map_iter_par<U: IntoIterator<Item: Send>>(
        self,
        f: impl Fn(&Par, Self::Item) -> U + Sync + Send,
    ) -> impl ParallelIterator<Item = U::Item> {
        self.flat_map_iter(move |item| f(&Par::new(), item))
    }

    #[inline]
    fn for_each_par(self, f: impl Fn(&Par, Self::Item) + Sync + Send) {
        self.for_each(move |item| f(&Par::new(), item));
    }

    #[inline]
    fn try_for_each_par<E: Send>(self, f: impl Fn(&Par, Self::Item) -> Result<(), E> + Sync + Send) -> Result<(), E> {
        self.try_for_each(move |item| f(&Par::new(), item))
    }

    #[inline]
    fn for_each_init_par<T>(
        self,
        init: impl Fn() -> T + Sync + Send,
        f: impl Fn(&Par, &mut T, Self::Item) + Sync + Send,
    ) {
        self.for_each_init(init, move |state, item| f(&Par::new(), state, item));
    }

    /// `fold`: per-split accumulators from `identity`.
    #[inline]
    fn fold_par<T: Send, Id: Fn() -> T + Sync + Send>(
        self,
        identity: Id,
        f: impl Fn(&Par, T, Self::Item) -> T + Sync + Send,
    ) -> rayon::iter::Fold<Self, Id, impl Fn(T, Self::Item) -> T + Sync + Send> {
        self.fold(identity, move |accumulator, item| f(&Par::new(), accumulator, item))
    }
}

impl<I: ParallelIterator> ParIteratorExt for I {}

/// A root `Par` while the workspace migrates to threading one from where a
/// link, a pool or a test starts. Every call is a public function that will
/// take `par: &Par` instead; this function then goes. Panics in a blocking
/// section, as `Par::enter` does.
#[doc(hidden)]
#[track_caller]
#[inline]
pub fn temp_root<R>(f: impl FnOnce(&Par) -> R) -> R {
    check_not_blocking();
    f(&Par::new())
}

#[track_caller]
#[inline]
fn check_not_blocking() {
    assert!(
        !rayon::in_blocking_section(),
        "a root Par inside a once-cell initializer or a held lock: parallel work there can hang the link"
    );
}

/// A `OnceLock` whose initializer cannot start parallel work: it must be
/// `Send`, so it cannot capture a `Par`.
pub struct Once<T>(std::sync::OnceLock<T>);

impl<T> Once<T> {
    pub const fn new() -> Self {
        Once(std::sync::OnceLock::new())
    }

    #[inline]
    pub fn get(&self) -> Option<&T> {
        self.0.get()
    }

    #[inline]
    pub fn get_mut(&mut self) -> Option<&mut T> {
        self.0.get_mut()
    }

    #[inline]
    pub fn take(&mut self) -> Option<T> {
        self.0.take()
    }

    #[inline]
    pub fn into_inner(self) -> Option<T> {
        self.0.into_inner()
    }

    /// The value, once another thread has stored it: blocks until then.
    #[inline]
    pub fn wait(&self) -> &T {
        let _section = rayon::BlockingSection::enter();
        self.0.wait()
    }

    /// Store `value` if the cell is empty; otherwise hand it back. To build a
    /// value in parallel, build it outside the cell, then `set` it.
    #[inline]
    pub fn set(&self, value: T) -> Result<(), T> {
        self.0.set(value)
    }

    /// The value, built by `init` on first use, on this thread; other
    /// callers wait while it is built.
    #[inline]
    pub fn get_or_init(&self, init: impl FnOnce() -> T + Send) -> &T {
        if let Some(value) = self.0.get() {
            return value;
        }
        self.0.get_or_init(|| {
            let _section = rayon::BlockingSection::enter();
            init()
        })
    }
}

impl<T> Default for Once<T> {
    fn default() -> Self {
        Self::new()
    }
}

/// A `std::sync::Once` whose initializer cannot start parallel work. Unlike
/// `Once<()>`, a panicking initializer poisons it: every later `call_once`
/// panics rather than running another initializer.
pub struct OnceFlag(std::sync::Once);

impl OnceFlag {
    pub const fn new() -> Self {
        OnceFlag(std::sync::Once::new())
    }

    #[inline]
    pub fn is_completed(&self) -> bool {
        self.0.is_completed()
    }

    /// Run `init` on the first call, on this thread; other callers wait
    /// while it runs.
    #[inline]
    pub fn call_once(&self, init: impl FnOnce() + Send) {
        if self.0.is_completed() {
            return;
        }
        self.0.call_once(|| {
            let _section = rayon::BlockingSection::enter();
            init();
        });
    }
}

impl Default for OnceFlag {
    fn default() -> Self {
        Self::new()
    }
}

impl<T> From<T> for Once<T> {
    fn from(value: T) -> Self {
        Once(std::sync::OnceLock::from(value))
    }
}

/// A copy of the cell: its value if it has one, else empty.
impl<T: Clone> Clone for Once<T> {
    fn clone(&self) -> Self {
        Once(self.0.clone())
    }
}

impl<T: std::fmt::Debug> std::fmt::Debug for Once<T> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.0.fmt(f)
    }
}

impl<T: PartialEq> PartialEq for Once<T> {
    fn eq(&self, other: &Self) -> bool {
        self.0 == other.0
    }
}

impl<T: Eq> Eq for Once<T> {}

/// A once-cell whose readers never wait, so it may be built in parallel.
/// Overlapping first callers each build it; the first value stored wins,
/// and the others are dropped. Suits values that are cheap to build twice,
/// or whose builds share their work (as by per-item claims).
pub struct RaceOnce<T>(std::sync::OnceLock<T>);

impl<T> RaceOnce<T> {
    pub const fn new() -> Self {
        RaceOnce(std::sync::OnceLock::new())
    }

    #[inline]
    pub fn get(&self) -> Option<&T> {
        self.0.get()
    }

    #[inline]
    pub fn set(&self, value: T) -> Result<(), T> {
        self.0.set(value)
    }

    /// The value, built by `init` (possibly in parallel) if none is stored.
    #[inline]
    pub fn get_or_init(&self, par: &Par, init: impl FnOnce(&Par) -> T) -> &T {
        if let Some(value) = self.0.get() {
            return value;
        }
        let value = init(par);
        // `set` waits only while another caller moves its value in.
        let _ = self.0.set(value);
        self.0.get().expect("a value was just stored")
    }
}

impl<T> Default for RaceOnce<T> {
    fn default() -> Self {
        Self::new()
    }
}

/// A copy of the cell: its value if it has one, else empty.
impl<T: Clone> Clone for RaceOnce<T> {
    fn clone(&self) -> Self {
        RaceOnce(self.0.clone())
    }
}

impl<T: std::fmt::Debug> std::fmt::Debug for RaceOnce<T> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.0.fmt(f)
    }
}

/// A `LazyLock`: the value, built by `F` on first use, on that thread.
/// `F` is `Send`, so it cannot capture a `Par` (and a `static`'s is a
/// function with nothing to capture).
pub struct Lazy<T, F = fn() -> T> {
    cell: Once<T>,
    init: std::sync::Mutex<Option<F>>,
}

impl<T, F: FnOnce() -> T + Send> Lazy<T, F> {
    pub const fn new(init: F) -> Self {
        Lazy { cell: Once::new(), init: std::sync::Mutex::new(Some(init)) }
    }

    /// The value, built on first use.
    #[inline]
    pub fn force(this: &Self) -> &T {
        // `F: Send` already keeps a `Par` out of the initializer.
        this.cell.0.get_or_init(|| {
            let _section = rayon::BlockingSection::enter();
            let init = this.init.lock().unwrap_or_else(std::sync::PoisonError::into_inner).take();
            init.expect("Lazy instance has previously been poisoned")()
        })
    }
}

impl<T, F: FnOnce() -> T + Send> std::ops::Deref for Lazy<T, F> {
    type Target = T;
    #[inline]
    fn deref(&self) -> &T {
        Lazy::force(self)
    }
}

/// A `Mutex` reached only through [`Mutex::with`], whose closure cannot start
/// parallel work: it must be `Send`, so it cannot capture a `Par`. A
/// poisoned lock is taken over as it is.
#[derive(Default)]
pub struct Mutex<T: ?Sized>(std::sync::Mutex<T>);

impl<T> Mutex<T> {
    pub const fn new(value: T) -> Self {
        Mutex(std::sync::Mutex::new(value))
    }

    #[inline]
    pub fn into_inner(self) -> T {
        self.0.into_inner().unwrap_or_else(std::sync::PoisonError::into_inner)
    }
}

impl<T: ?Sized> Mutex<T> {
    /// `f` of the value, locked.
    #[inline]
    pub fn with<R>(&self, f: impl FnOnce(&mut T) -> R + Send) -> R {
        let _section = rayon::BlockingSection::enter();
        let mut guard = self.0.lock().unwrap_or_else(std::sync::PoisonError::into_inner);
        f(&mut guard)
    }

    /// `f` of the value if it is not locked now, else `None`.
    #[inline]
    pub fn try_with<R>(&self, f: impl FnOnce(&mut T) -> R + Send) -> Option<R> {
        let _section = rayon::BlockingSection::enter();
        let mut guard = match self.0.try_lock() {
            Ok(guard) => guard,
            Err(std::sync::TryLockError::Poisoned(poisoned)) => poisoned.into_inner(),
            Err(std::sync::TryLockError::WouldBlock) => return None,
        };
        Some(f(&mut guard))
    }

    /// The value, unlocked: `&mut self` proves no one else holds it.
    #[inline]
    pub fn get_mut(&mut self) -> &mut T {
        self.0.get_mut().unwrap_or_else(std::sync::PoisonError::into_inner)
    }
}

impl<T: ?Sized + std::fmt::Debug> std::fmt::Debug for Mutex<T> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.0.fmt(f)
    }
}

/// A `Condvar` for a [`Mutex`].
#[derive(Default, Debug)]
pub struct Condvar(std::sync::Condvar);

impl Condvar {
    pub const fn new() -> Self {
        Condvar(std::sync::Condvar::new())
    }

    #[inline]
    pub fn notify_one(&self) {
        self.0.notify_one();
    }

    #[inline]
    pub fn notify_all(&self) {
        self.0.notify_all();
    }

    /// Lock `mutex`, wait while `condition` holds, then `f` of the value,
    /// still locked.
    #[inline]
    pub fn wait_while<T, R>(
        &self,
        mutex: &Mutex<T>,
        mut condition: impl FnMut(&mut T) -> bool + Send,
        f: impl FnOnce(&mut T) -> R + Send,
    ) -> R {
        let _section = rayon::BlockingSection::enter();
        let guard = mutex.0.lock().unwrap_or_else(std::sync::PoisonError::into_inner);
        let mut guard =
            self.0.wait_while(guard, |value| condition(value)).unwrap_or_else(std::sync::PoisonError::into_inner);
        f(&mut guard)
    }
}

/// One holder at a time, of a turn that may span parallel work: a process's
/// LTO plugin session, LLVM's global set-up. Waiting for a turn blocks;
/// holding one is not a blocking section, so its holder may start parallel
/// work (unlike a [`Mutex`], whose closure cannot).
///
/// That is safe only while no task of the holder's parallel work can wait for
/// the same turnstile on a thread that holds part of that work: a worker that
/// waits for a turn after taking one of the holder's own jobs would wait for
/// ever. Each user must say why that cannot happen (typically: the turnstile
/// orders whole links, and each link runs its parallel work on its own pool,
/// whose workers never run another pool's jobs).
pub struct Turnstile {
    busy: Mutex<bool>,
    freed: Condvar,
}

impl Turnstile {
    pub const fn new() -> Self {
        Turnstile { busy: Mutex::new(false), freed: Condvar::new() }
    }

    /// Wait for the turn, and hold it until the `Turn` drops.
    pub fn enter(&self) -> Turn<'_> {
        self.freed.wait_while(&self.busy, |busy| *busy, |busy| *busy = true);
        Turn(self)
    }
}

impl Default for Turnstile {
    fn default() -> Self {
        Self::new()
    }
}

/// A [`Turnstile`]'s turn, given back when dropped (unwinding too).
pub struct Turn<'a>(&'a Turnstile);

impl Drop for Turn<'_> {
    fn drop(&mut self) {
        self.0.busy.with(|busy| *busy = false);
        self.0.freed.notify_one();
    }
}

impl std::fmt::Debug for Turn<'_> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("Turn")
    }
}

/// A `std::sync::Barrier`.
#[derive(Debug)]
pub struct Barrier(std::sync::Barrier);

impl Barrier {
    pub fn new(threads: usize) -> Self {
        Barrier(std::sync::Barrier::new(threads))
    }

    /// Wait until `threads` callers are waiting; true for one of them.
    #[inline]
    pub fn wait(&self) -> bool {
        let _section = rayon::BlockingSection::enter();
        self.0.wait().is_leader()
    }
}

#[cfg(test)]
mod tests;

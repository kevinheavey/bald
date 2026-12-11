//! Parallel work and blocking, kept apart by the type checker.
//!
//! A Rayon worker that waits inside `join` runs other queued jobs. If it
//! waits while holding something other threads block on (an initializing
//! `OnceLock`, a `Mutex` guard), a job that blocks on the same thing never
//! returns, and neither does the worker: the link hangs at 0% CPU
//! (`bald-dso-definitions` did, linking against libstdc++).
//!
//! Two capabilities rule that out:
//!
//! - [`Par`] permits parallel work. Its methods hand each task a fresh
//!   `&mut Par` as an argument; `Par` is neither `Send` nor `Sync`, so no
//!   closure that runs elsewhere can capture one.
//! - [`Seq`] permits blocking: [`Once::get_or_init`] and [`Mutex::lock`]
//!   take `&mut Seq`. A `Par` lends its `Seq` with [`Par::seq`], which
//!   borrows the `Par` mutably: while a cell initializes or a guard lives,
//!   the borrow checker refuses any use of that `Par`. An initializer gets
//!   only a `Seq`, so it cannot start parallel work.
//!
//! Every way to reach a fresh `Par` or `Seq` (a root, a task, an
//! initializer) runs a `Send` closure, which cannot capture a `Par`: a scope
//! reaches at most one `Par`, and while it blocks, that one is borrowed.
//!
//! A cell whose readers never wait, [`RaceOnce`], may be built in parallel:
//! overlapping callers each build it and the first stored value wins.
//!
//! Two gaps remain, closed at run time. [`Par::enter`] makes a root `Par`
//! anywhere, and code that calls Rayon directly needs no `Par` at all; the
//! blocking sections these types open make both panic, deterministically,
//! when they start parallel work inside one (`rayon::BlockingSection`).
//!
//! ```compile_fail
//! # use bald_par::{Once, Par};
//! // The shape that hung: a parallel fill inside a once-cell initializer.
//! fn fill(cell: &Once<Vec<u32>>, par: &mut Par, items: &[u32]) -> usize {
//!     cell.get_or_init(par.seq(), |_| par.map(items, 1, |_, &x| x * 2)).len()
//! }
//! ```
//!
//! ```compile_fail
//! # use bald_par::{Mutex, Par};
//! // A guard held across parallel work.
//! fn sum(lock: &Mutex<u32>, par: &mut Par, items: &[u32]) {
//!     let mut total = lock.lock(par.seq());
//!     *total += par.map(items, 1, |_, &x| x).iter().sum::<u32>();
//! }
//! ```

use rayon::prelude::*;
use std::marker::PhantomData;

/// Permission to start parallel work. Zero-sized; not `Send` or `Sync`.
pub struct Par {
    seq: Seq,
}

/// Permission to block on a [`Once`] or a [`Mutex`]. Zero-sized; not `Send`
/// or `Sync`. Holding one says nothing about parallel work: that needs a
/// [`Par`].
pub struct Seq {
    _thread: PhantomData<*const ()>,
}

impl Par {
    #[inline]
    fn new() -> Self {
        Par { seq: Seq::new() }
    }

    /// Run `f` with a root `Par`. Panics inside a blocking section, where
    /// parallel work could hang the link; anywhere else, starting a root is
    /// as safe as calling Rayon. `f` is `Send` so that it cannot capture
    /// another `Par`: one scope never reaches two.
    #[track_caller]
    pub fn enter<R>(f: impl FnOnce(&mut Par) -> R + Send) -> R {
        assert!(
            !rayon::in_blocking_section(),
            "Par::enter inside a once-cell initializer or a held lock: parallel work there can hang the link"
        );
        f(&mut Par::new())
    }

    /// This `Par`'s permission to block. The `Par` stays borrowed for as long
    /// as the `Seq` is in use: no parallel work while a cell initializes or
    /// a guard lives.
    #[inline]
    pub fn seq(&mut self) -> &mut Seq {
        &mut self.seq
    }

    /// `a` and `b`, potentially in parallel, as `rayon::join`.
    #[inline]
    pub fn join<A: Send, B: Send>(
        &self,
        a: impl FnOnce(&mut Par) -> A + Send,
        b: impl FnOnce(&mut Par) -> B + Send,
    ) -> (A, B) {
        rayon::join(|| a(&mut Par::new()), || b(&mut Par::new()))
    }

    /// `f` of each item, in order, in tasks of at least `min_len` items.
    #[inline]
    pub fn map<T: Sync, U: Send>(&self, items: &[T], min_len: usize, f: impl Fn(&mut Par, &T) -> U + Sync) -> Vec<U> {
        items.par_iter().with_min_len(min_len).map(|item| f(&mut Par::new(), item)).collect()
    }

    /// The `Some` results of `f`, in item order.
    #[inline]
    pub fn filter_map<T: Sync, U: Send>(
        &self,
        items: &[T],
        min_len: usize,
        f: impl Fn(&mut Par, &T) -> Option<U> + Sync,
    ) -> Vec<U> {
        items.par_iter().with_min_len(min_len).filter_map(|item| f(&mut Par::new(), item)).collect()
    }

    /// `f` of each item, in tasks of at least `min_len` items.
    #[inline]
    pub fn for_each<T: Sync>(&self, items: &[T], min_len: usize, f: impl Fn(&mut Par, &T) + Sync) {
        items.par_iter().with_min_len(min_len).for_each(|item| f(&mut Par::new(), item));
    }

    /// `f` of each `size`-item chunk.
    #[inline]
    pub fn for_each_chunk<T: Sync>(&self, items: &[T], size: usize, f: impl Fn(&mut Par, &[T]) + Sync) {
        items.par_chunks(size).for_each(|chunk| f(&mut Par::new(), chunk));
    }

    /// `items` sorted by `key`, not stably.
    #[inline]
    pub fn sort_unstable_by_key<T: Send, K: Ord>(&self, items: &mut [T], key: impl Fn(&T) -> K + Sync) {
        items.par_sort_unstable_by_key(key);
    }
}

impl Seq {
    #[inline]
    fn new() -> Self {
        Seq { _thread: PhantomData }
    }

    /// Run `f` with a `Seq`. Always allowed: a `Seq` only permits blocking,
    /// and blocking without parallel work cannot wait on its own thread.
    /// `f` is `Send` so that it cannot capture a `Par` to use while it
    /// blocks.
    #[inline]
    pub fn enter<R>(f: impl FnOnce(&mut Seq) -> R + Send) -> R {
        f(&mut Seq::new())
    }
}

/// A `OnceLock` whose initializer cannot start parallel work.
pub struct Once<T>(std::sync::OnceLock<T>);

impl<T> Once<T> {
    pub const fn new() -> Self {
        Once(std::sync::OnceLock::new())
    }

    #[inline]
    pub fn get(&self) -> Option<&T> {
        self.0.get()
    }

    /// Store `value` if the cell is empty; otherwise hand it back. Waits
    /// only while another caller stores, never while one builds: build a
    /// value in parallel outside the cell, then `set` it.
    #[inline]
    pub fn set(&self, value: T) -> Result<(), T> {
        self.0.set(value)
    }

    /// The value, built by `init` on first use. Other callers wait while it
    /// is built; `init` gets only a `Seq`, and is `Send` so it cannot capture
    /// a `Par`: it builds on this thread.
    #[inline]
    pub fn get_or_init(&self, seq: &mut Seq, init: impl FnOnce(&mut Seq) -> T + Send) -> &T {
        if let Some(value) = self.0.get() {
            return value;
        }
        self.0.get_or_init(|| {
            let _section = rayon::BlockingSection::enter();
            init(seq)
        })
    }
}

/// A copy of the cell: its value if it has one, else empty.
impl<T: Clone> Clone for Once<T> {
    fn clone(&self) -> Self {
        Once(self.0.clone())
    }
}

impl<T> Default for Once<T> {
    fn default() -> Self {
        Self::new()
    }
}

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

    /// The value, built by `init` (possibly in parallel) if none is stored.
    #[inline]
    pub fn get_or_init(&self, par: &mut Par, init: impl FnOnce(&mut Par) -> T) -> &T {
        if let Some(value) = self.0.get() {
            return value;
        }
        let value = init(par);
        // `set` waits only while another caller moves its value in.
        let _ = self.0.set(value);
        self.0.get().expect("a value was just stored")
    }
}

/// A copy of the cell: its value if it has one, else empty.
impl<T: Clone> Clone for RaceOnce<T> {
    fn clone(&self) -> Self {
        RaceOnce(self.0.clone())
    }
}

impl<T> Default for RaceOnce<T> {
    fn default() -> Self {
        Self::new()
    }
}

/// A `Mutex` whose guard keeps parallel work from starting while it lives.
pub struct Mutex<T>(std::sync::Mutex<T>);

impl<T> Mutex<T> {
    pub const fn new(value: T) -> Self {
        Mutex(std::sync::Mutex::new(value))
    }

    /// The value, locked. `seq` (and the `Par` it came from) stays borrowed
    /// until the guard drops; a poisoned lock is taken over as it is.
    #[inline]
    pub fn lock<'a>(&'a self, seq: &'a mut Seq) -> Guard<'a, T> {
        let section = rayon::BlockingSection::enter();
        let inner = self.0.lock().unwrap_or_else(std::sync::PoisonError::into_inner);
        Guard { inner, seq, _section: section }
    }
}

/// A [`Mutex`]'s lock, with the `Seq` it borrowed for nested blocking.
pub struct Guard<'a, T> {
    inner: std::sync::MutexGuard<'a, T>,
    seq: &'a mut Seq,
    _section: rayon::BlockingSection,
}

impl<T> Guard<'_, T> {
    /// Permission to block again while this guard lives (another lock or
    /// cell): ordering those is the caller's business, as with any locks.
    #[inline]
    pub fn seq(&mut self) -> &mut Seq {
        self.seq
    }
}

impl<T> std::ops::Deref for Guard<'_, T> {
    type Target = T;
    #[inline]
    fn deref(&self) -> &T {
        &self.inner
    }
}

impl<T> std::ops::DerefMut for Guard<'_, T> {
    #[inline]
    fn deref_mut(&mut self) -> &mut T {
        &mut self.inner
    }
}

#[cfg(test)]
mod tests;

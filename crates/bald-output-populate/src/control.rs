//! When the preparing workers may go on: how far, whether to start, and
//! when to stop. With `--cfg loom` the controller runs on Loom's atomics
//! and locks, and its unit tests check every wait and notification.

#[cfg(loom)]
use crate::loom_sync::{AtomicBool, AtomicUsize, Condvar, Mutex};
#[cfg(not(loom))]
use bald_par::{Condvar, Mutex};
use std::sync::atomic::Ordering;
#[cfg(not(loom))]
use std::sync::atomic::{AtomicBool, AtomicUsize};

/// A released hold leaves the byte limit unchanged when taking the minimum.
#[repr(transparent)]
pub(crate) struct FastHold(AtomicUsize);

impl FastHold {
    pub(crate) const RELEASED: usize = usize::MAX;

    fn new() -> Self {
        Self(AtomicUsize::new(Self::RELEASED))
    }

    fn pause_at(&self, bytes: usize) {
        self.0.store(bytes, Ordering::Release);
    }

    pub(crate) fn release(&self) {
        self.0.store(Self::RELEASED, Ordering::Release);
    }

    pub(crate) fn limit(&self) -> usize {
        self.0.load(Ordering::Acquire)
    }
}

/// Shared with the preparing workers: when to stop, and how far they may go.
///
/// The output size is only an estimate until the link knows its live input,
/// and preparing past the final size costs twice: its pages count against
/// memory, and truncating them back is serial. Workers wait at `limit`
/// until it is raised or they are stopped.
pub struct Control {
    pub(crate) stop: AtomicBool,
    pub(crate) deferred_start: AtomicBool,
    /// Wait for the layout to release another range without polling. The
    /// mutex pairs the predicate check with notification, preventing lost wakes.
    pub(crate) progress: (Mutex<()>, Condvar),
    pub(crate) limit: AtomicUsize,
    /// See [`Self::hold_while_fast`]; `usize::MAX` when there is none.
    pub(crate) fast_hold: FastHold,
    pub(crate) fast_rate: AtomicUsize,
    /// Bytes the file backs. A growable mapping extends past the file, and
    /// workers never fault beyond its end.
    pub(crate) end: AtomicUsize,
    /// The size [`Self::grow_to`] asked for and a worker has yet to apply.
    pub(crate) requested: AtomicUsize,
    /// See [`Self::reserve_first`]; zero when there is none.
    pub(crate) reserve: AtomicUsize,
    pub(crate) failed: AtomicBool,
    grow: Option<Mutex<std::fs::File>>,
    /// The file offset the mapping starts at; [`Self::extend`] sizes the
    /// file past it.
    base: u64,
}

impl Control {
    pub fn new(limit: usize) -> Self {
        Self {
            stop: AtomicBool::new(false),
            deferred_start: AtomicBool::new(false),
            progress: (Mutex::new(()), Condvar::new()),
            limit: AtomicUsize::new(limit),
            fast_hold: FastHold::new(),
            fast_rate: AtomicUsize::new(0),
            end: AtomicUsize::new(usize::MAX),
            requested: AtomicUsize::new(0),
            reserve: AtomicUsize::new(0),
            failed: AtomicBool::new(false),
            grow: None,
            base: 0,
        }
    }

    /// For a mapping longer than its file, which is `file_len` bytes long:
    /// [`Self::grow_to`] extends the file, and with it the prepared range.
    pub fn growable(limit: usize, file_len: usize, file: std::fs::File) -> Self {
        Self::growable_at(0, limit, file_len, file)
    }

    /// [`Self::growable`] for a mapping that starts `base` bytes into its
    /// file: `file_len` and every size are then counted from `base`.
    pub fn growable_at(base: u64, limit: usize, file_len: usize, file: std::fs::File) -> Self {
        Self { end: AtomicUsize::new(file_len), grow: Some(Mutex::new(file)), base, ..Self::new(limit) }
    }

    /// The bytes the file backs, if the mapping can grow past them.
    #[cfg(any(target_os = "linux", test))]
    pub(crate) fn file_len(&self) -> Option<usize> {
        self.grow.is_some().then(|| self.end.load(Ordering::Acquire))
    }

    /// Extend a growable mapping's file to `bytes` (reserving its blocks) so
    /// preparation can continue there. Prefer a lower bound or cap the
    /// estimate. Pages past the final size are truncated again, serially.
    /// `bytes` is only evaluated for a growable mapping.
    pub fn grow_to(&self, bytes: impl FnOnce() -> usize) {
        if self.grow.is_some() {
            self.requested.fetch_max(bytes(), Ordering::AcqRel);
            self.notify_progress();
        }
    }

    /// Perform a pending [`Self::grow_to`].
    pub(crate) fn extend(&self) {
        let Some(file) = &self.grow else {
            return;
        };
        file.with(|file| {
            let end = self.end.load(Ordering::Acquire);
            let bytes = self.requested.load(Ordering::Acquire);
            if bytes <= end || self.stopped() {
                return;
            }
            if file.set_len(self.base + bytes as u64).is_err() {
                // Stop asking; preparation keeps the range it has.
                self.requested.store(end, Ordering::Release);
                return;
            }
            #[cfg(target_os = "linux")]
            {
                use nix::fcntl::{FallocateFlags, fallocate};
                let reserved = fallocate(
                    &*file,
                    FallocateFlags::empty(),
                    (self.base + end as u64) as libc::off_t,
                    (bytes - end) as libc::off_t,
                );
                if reserved.is_err() && self.reserve.load(Ordering::Acquire) != 0 {
                    // A fresh mapping must only fault reserved pages. The
                    // writer will retry with the image's exact size.
                    self.requested.store(end, Ordering::Release);
                    return;
                }
            }
            self.end.store(bytes, Ordering::Release);
            self.notify_progress();
        });
    }

    /// Reserve the file's first `bytes` before preparing any page, on the
    /// preparing thread: a 2 GiB fallocate held Clang debug's link thread
    /// for 62 ms. Without the reservation a full disk would fault a page
    /// with SIGBUS, so a failed one prepares nothing (see [`Self::failed`]).
    pub fn reserve_first(&self, bytes: usize) {
        self.reserve.store(bytes, Ordering::Release);
    }

    /// Whether [`Self::reserve_first`] failed; the mapping is then unusable.
    pub fn failed(&self) -> bool {
        self.failed.load(Ordering::Acquire)
    }

    /// Can the writer treat the whole mapping as backed by the file?
    /// After a failed shrink the virtual range can still extend beyond
    /// the last successful reservation.
    pub fn covers_mapping(&self, len: usize) -> bool {
        !self.failed() && len <= self.end.load(Ordering::Acquire)
    }

    pub fn stop(&self) {
        self.stop.store(true, Ordering::Release);
        self.notify_progress();
    }

    pub(crate) fn stopped(&self) -> bool {
        self.stop.load(Ordering::Relaxed)
    }

    /// Let workers prepare up to `bytes` and no further: a held reservation
    /// continues, and one priced past its image stops early.
    pub fn settle_at(&self, bytes: usize) {
        self.fast_hold.release();
        self.limit.store(bytes, Ordering::Release);
        self.notify_progress();
    }

    /// Let preparation reach `bytes`, where the image is known to extend,
    /// growing a growable reservation there. Lowers neither: an earlier
    /// layout of the link (one sizing RELR, say) may end sooner.
    pub fn reach(&self, bytes: usize) {
        self.limit.fetch_max(bytes, Ordering::AcqRel);
        self.grow_to(|| bytes);
        self.notify_progress();
    }

    /// Pause a fresh output's preparation at `bytes` until it settles, but
    /// only if preparation reaches `bytes` at `bytes_per_second` or faster
    /// (counted from its start). Pages past the image are truncated again,
    /// serially, and fast preparation outruns the estimate; slow preparation
    /// would catch up late.
    pub fn hold_while_fast(&self, bytes: usize, bytes_per_second: usize) {
        self.fast_rate.store(bytes_per_second, Ordering::Relaxed);
        self.fast_hold.pause_at(bytes);
        self.notify_progress();
    }

    /// Defer worker creation until `resume`; reserve the file first as usual.
    /// Consuming the controller restricts this to its initialization.
    pub fn with_deferred_start(self) -> Self {
        self.deferred_start.store(true, Ordering::Relaxed);
        self
    }

    pub fn resume(&self) {
        if self.deferred_start.swap(false, Ordering::Release) {
            self.notify_progress();
        }
    }

    pub(crate) fn wait_for_start(&self) {
        self.progress.1.wait_while(
            &self.progress.0,
            |_| {
                #[cfg(test)]
                checking_predicate();
                self.deferred_start.load(Ordering::Acquire) && !self.stopped()
            },
            |_| (),
        );
    }

    pub(crate) fn notify_progress(&self) {
        self.progress.0.with(|_| self.progress.1.notify_all());
    }

    pub(crate) fn wait_for_progress(&self, off: usize, reused: bool) {
        self.progress.1.wait_while(
            &self.progress.0,
            |_| {
                #[cfg(test)]
                checking_predicate();
                let end = self.end.load(Ordering::Acquire);
                let hold = if reused { FastHold::RELEASED } else { self.fast_hold.limit() };
                !self.stopped()
                    && off >= self.limit.load(Ordering::Acquire).min(end).min(hold)
                    && !(off >= end && self.requested.load(Ordering::Acquire) > end)
            },
            |_| (),
        );
    }
}

/// Called with the progress mutex held, on each predicate check.
#[cfg(test)]
fn checking_predicate() {
    #[cfg(not(loom))]
    crate::tests::checking_predicate();
    #[cfg(loom)]
    loom_model::checking_predicate();
}

#[cfg(all(test, loom))]
mod loom_model;

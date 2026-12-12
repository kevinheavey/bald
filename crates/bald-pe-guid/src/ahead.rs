//! A link's per-object GUID digests, worked out ahead of the section
//! planning that takes them.
//!
//! The identity (`bald_pe_write_plan::codeview_guid_and_digests`) hashes every
//! input object whole, which first-touches most of the link's mapped input
//! pages: on Chromium's link 1.77 million page faults, inside section planning
//! on the critical path. Its inputs are known from the start of the link, so a
//! link registers its objects here and hashes them beside COMDAT, GC and ICF
//! planning. Objects are claimed one at a time, so planning's own call, if
//! the work is not done by then, claims the rest in its pool rather than
//! waiting idle (uv's link waited 56 ms, Clang's 41).
//!
//! Entries are keyed by the address and length of the link's object array,
//! which no two concurrent links share. A computation that panics leaves its
//! entry gone: the caller then works the digests out itself.

use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, Condvar, Mutex, OnceLock, PoisonError};

struct Entry {
    key: (usize, usize),
    /// The next object to claim.
    next: AtomicUsize,
    /// Objects claimed but not yet hashed, or not yet claimed.
    remaining: AtomicUsize,
    digests: Box<[OnceLock<[u8; 16]>]>,
    /// Failed, withdrawn or taken: later callers work the digests out.
    gone: AtomicBool,
    lock: Mutex<()>,
    changed: Condvar,
}

impl Entry {
    fn notify(&self) {
        let _guard = self.lock.lock().unwrap_or_else(PoisonError::into_inner);
        self.changed.notify_all();
    }

    fn work(&self, digest: &(dyn Fn(usize) -> [u8; 16] + Sync)) {
        while !self.gone.load(Ordering::Relaxed) {
            let index = self.next.fetch_add(1, Ordering::Relaxed);
            let Some(slot) = self.digests.get(index) else {
                return;
            };
            let _ = slot.set(digest(index));
            if self.remaining.fetch_sub(1, Ordering::AcqRel) == 1 {
                self.notify();
            }
        }
    }

    fn fail(&self) {
        self.gone.store(true, Ordering::Release);
        self.notify();
    }
}

static ENTRIES: Mutex<Vec<Arc<Entry>>> = Mutex::new(Vec::new());

/// Digests being worked out; dropped, they are withdrawn.
pub struct Ticket(Arc<Entry>);

/// Announce that the digests of the objects at `key` (their array's address
/// and length) are being worked out.
pub fn register(key: (usize, usize)) -> Ticket {
    let entry = Arc::new(Entry {
        key,
        next: AtomicUsize::new(0),
        remaining: AtomicUsize::new(key.1),
        digests: (0..key.1).map(|_| OnceLock::new()).collect(),
        gone: AtomicBool::new(false),
        lock: Mutex::new(()),
        changed: Condvar::new(),
    });
    ENTRIES.lock().unwrap_or_else(PoisonError::into_inner).push(entry.clone());
    Ticket(entry)
}

impl Ticket {
    /// Hash unclaimed objects with `digest` until none is left; several
    /// threads may work at once.
    pub fn work(&self, digest: &(dyn Fn(usize) -> [u8; 16] + Sync)) {
        self.0.work(digest);
    }

    /// Give the work up: callers waiting for it work the digests out.
    pub fn fail(&self) {
        self.0.fail();
    }
}

impl Drop for Ticket {
    fn drop(&mut self) {
        ENTRIES.lock().unwrap_or_else(PoisonError::into_inner).retain(|entry| !Arc::ptr_eq(entry, &self.0));
        if self.0.remaining.load(Ordering::Acquire) != 0 {
            self.0.fail();
        }
    }
}

/// The digests registered for the objects at `key`: the objects nobody has
/// claimed yet are hashed with `digest` in the current pool, then the
/// in-flight ones awaited. `None` when none is registered, the work failed,
/// or the digests were already taken.
pub fn take(key: (usize, usize), digest: &(dyn Fn(usize) -> [u8; 16] + Sync)) -> Option<Vec<[u8; 16]>> {
    let entry =
        ENTRIES.lock().unwrap_or_else(PoisonError::into_inner).iter().find(|entry| entry.key == key).cloned()?;
    if entry.gone.load(Ordering::Acquire) {
        return None;
    }
    if entry.remaining.load(Ordering::Acquire) != 0 {
        // The registered workers run below normal priority and would
        // otherwise wait out a busy machine's normal-priority work.
        bald_execution::raise_lowered_threads();
        rayon::broadcast(|_| entry.work(digest));
        let mut guard = entry.lock.lock().unwrap_or_else(PoisonError::into_inner);
        while entry.remaining.load(Ordering::Acquire) != 0 && !entry.gone.load(Ordering::Acquire) {
            guard = entry.changed.wait(guard).unwrap_or_else(PoisonError::into_inner);
        }
    }
    // Taken once: a later caller works the digests out itself.
    if entry.gone.swap(true, Ordering::AcqRel) || entry.remaining.load(Ordering::Acquire) != 0 {
        return None;
    }
    entry.digests.iter().map(|slot| slot.get().copied()).collect()
}

#[cfg(test)]
mod tests {
    fn digest(index: usize) -> [u8; 16] {
        [index as u8; 16]
    }

    #[test]
    fn registered_digests_are_taken_once_and_withdrawn_with_their_ticket() {
        let key = (0x1000, 3);
        assert!(super::take(key, &digest).is_none());
        let ticket = super::register(key);
        let taken = std::thread::scope(|scope| {
            let waiter = scope.spawn(|| super::take(key, &digest));
            ticket.work(&digest);
            waiter.join().unwrap()
        });
        assert_eq!(taken, Some(vec![[0; 16], [1; 16], [2; 16]]));
        // Taken once; a second caller works them out itself.
        assert!(super::take(key, &digest).is_none());
        drop(ticket);
        assert!(super::take(key, &digest).is_none());
    }

    #[test]
    fn a_taker_hashes_what_nobody_claimed() {
        let key = (0x4000, 5);
        let ticket = super::register(key);
        assert_eq!(super::take(key, &digest), Some((0..5).map(digest).collect()));
        drop(ticket);
    }

    #[test]
    fn a_failed_or_withdrawn_computation_releases_its_waiter() {
        let key = (0x2000, 1);
        let ticket = super::register(key);
        ticket.fail();
        assert!(super::take(key, &digest).is_none());
        drop(ticket);
        let withdrawn = super::register((0x3000, 1));
        drop(withdrawn);
        assert!(super::take((0x3000, 1), &digest).is_none());
    }
}

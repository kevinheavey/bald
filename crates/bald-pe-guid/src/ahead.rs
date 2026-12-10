//! A link's GUID identity, worked out ahead of the section planning that
//! takes it.
//!
//! The identity (`bald_pe_write_plan::codeview_guid_and_digests`) hashes every
//! input object whole, which first-touches most of the link's mapped input
//! pages: on Chromium's link 1.77 million page faults, inside section planning
//! on the critical path. Its inputs are known from the start of the link, so a
//! link registers its objects here, works the identity out beside COMDAT, GC
//! and ICF planning, and the planning's own call takes the result.
//!
//! Entries are keyed by the address and length of the link's object array,
//! which no two concurrent links share. A computation that panics leaves its
//! entry gone: the caller then works the identity out itself.

use std::sync::{Arc, Condvar, Mutex, PoisonError};

/// A link's GUID and the per-object digests it mixes.
pub type Identity = ([u8; 16], Vec<[u8; 16]>);

enum State {
    Pending,
    Ready(Identity),
    Gone,
}

struct Entry {
    key: (usize, usize),
    state: Mutex<State>,
    changed: Condvar,
}

static ENTRIES: Mutex<Vec<Arc<Entry>>> = Mutex::new(Vec::new());

/// An identity being worked out; dropped, it is withdrawn.
pub struct Ticket(Arc<Entry>);

/// Announce that the identity of the objects at `key` (their array's address
/// and length) is being worked out.
pub fn register(key: (usize, usize)) -> Ticket {
    let entry = Arc::new(Entry { key, state: Mutex::new(State::Pending), changed: Condvar::new() });
    ENTRIES.lock().unwrap_or_else(PoisonError::into_inner).push(entry.clone());
    Ticket(entry)
}

impl Ticket {
    /// Publish the identity, or `None` when working it out failed.
    pub fn fulfil(&self, identity: Option<Identity>) {
        *self.0.state.lock().unwrap_or_else(PoisonError::into_inner) = identity.map_or(State::Gone, State::Ready);
        self.0.changed.notify_all();
    }
}

impl Drop for Ticket {
    fn drop(&mut self) {
        ENTRIES.lock().unwrap_or_else(PoisonError::into_inner).retain(|entry| !Arc::ptr_eq(entry, &self.0));
        let mut state = self.0.state.lock().unwrap_or_else(PoisonError::into_inner);
        if matches!(*state, State::Pending) {
            *state = State::Gone;
            self.0.changed.notify_all();
        }
    }
}

/// The identity registered for the objects at `key`, once worked out; `None`
/// when none is registered or working it out failed.
pub fn take(key: (usize, usize)) -> Option<Identity> {
    let entry =
        ENTRIES.lock().unwrap_or_else(PoisonError::into_inner).iter().find(|entry| entry.key == key).cloned()?;
    let mut state = entry.state.lock().unwrap_or_else(PoisonError::into_inner);
    loop {
        match std::mem::replace(&mut *state, State::Gone) {
            State::Pending => {
                *state = State::Pending;
                // Its below-normal workers would otherwise wait out a busy
                // machine's normal-priority work.
                bald_execution::raise_lowered_threads();
                state = entry.changed.wait(state).unwrap_or_else(PoisonError::into_inner);
            }
            State::Ready(identity) => return Some(identity),
            State::Gone => return None,
        }
    }
}

#[cfg(test)]
mod tests {
    #[test]
    fn a_registered_identity_is_taken_once_and_withdrawn_with_its_ticket() {
        let key = (0x1000, 3);
        assert!(super::take(key).is_none());
        let ticket = super::register(key);
        let worker = std::thread::scope(|scope| {
            let waiter = scope.spawn(|| super::take(key));
            std::thread::sleep(std::time::Duration::from_millis(20));
            ticket.fulfil(Some(([7; 16], vec![[1; 16]; 3])));
            waiter.join().unwrap()
        });
        assert_eq!(worker, Some(([7; 16], vec![[1; 16]; 3])));
        // Taken once; a second caller works it out itself.
        assert!(super::take(key).is_none());
        drop(ticket);
        assert!(super::take(key).is_none());
    }

    #[test]
    fn a_failed_or_withdrawn_computation_releases_its_waiter() {
        let key = (0x2000, 1);
        let ticket = super::register(key);
        std::thread::scope(|scope| {
            let waiter = scope.spawn(|| super::take(key));
            std::thread::sleep(std::time::Duration::from_millis(20));
            drop(ticket);
            assert!(waiter.join().unwrap().is_none());
        });
        let failed = super::register((0x3000, 1));
        failed.fulfil(None);
        assert!(super::take((0x3000, 1)).is_none());
    }
}

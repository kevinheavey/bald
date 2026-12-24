//! Facts worked out before the merge that wants them.
//!
//! While a link reads its objects, their symbol tables keep about ten threads
//! busy, and the merge's first half needs nothing but one object at a time.
//! Done then, on the other CPUs, it does not compete with section planning.

use super::{Facts, Scratch, embedded};
use bald_par::{Condvar, Mutex};
use rustc_hash::{FxHashMap, FxHashSet};
use std::collections::VecDeque;
use std::sync::Arc;

/// A type stream's identity within a link: where it is, and its length.
type Key = (usize, usize);

fn key(types: &[u8]) -> Key {
    (types.as_ptr().addr(), types.len())
}

/// The facts found so far of a link's type streams, which stay in place for
/// as long as the link does.
#[derive(Clone, Default)]
pub struct Ready(Arc<Mutex<FxHashMap<Key, Facts>>>);

impl Ready {
    /// The facts of `types`, if they were found, once.
    pub fn take(&self, types: &[u8]) -> Option<Facts> {
        self.0.with(|facts| facts.remove(&key(types)))
    }
}

/// Type streams smaller than this wait for the merge.
const MIN_BYTES: usize = 4 << 10;
/// Larger ones do too: the link would wait for one that is under way.
const MAX_BYTES: usize = 8 << 20;

#[derive(Default)]
struct State<'a> {
    waiting: VecDeque<&'a [u8]>,
    /// The bytes offered so far.
    offered: usize,
    seen: FxHashSet<Key>,
    closed: bool,
}

/// The type streams that no worker has taken yet.
#[derive(Default)]
pub struct Queue<'a> {
    state: Mutex<State<'a>>,
    changed: Condvar,
    ready: Ready,
}

impl<'a> Queue<'a> {
    /// Find the facts of `types` ahead, if a worker has the time.
    pub fn offer(&self, types: &'a [u8]) {
        if !(MIN_BYTES..=MAX_BYTES).contains(&types.len()) {
            return;
        }
        self.state.with(|state| {
            if !state.closed && state.seen.insert(key(types)) {
                state.offered += types.len();
                state.waiting.push_back(types);
            }
        });
        self.changed.notify_one();
    }

    /// Wait until `bytes` were offered: false if the queue closed before.
    pub fn wait_for(&self, bytes: usize) -> bool {
        self.changed.wait_while(&self.state, |state| state.offered < bytes && !state.closed, |state| !state.closed)
    }

    /// Work until the queue is closed. Streams that cannot be used, or have
    /// errors, are left for the merge to find again, and report in order.
    pub fn work(&self) {
        let mut scratch = Scratch::default();
        loop {
            let next = self.changed.wait_while(
                &self.state,
                |state| state.waiting.is_empty() && !state.closed,
                |state| if state.closed { None } else { state.waiting.pop_front() },
            );
            let Some(types) = next else { return };
            if let Ok(Some(facts)) = embedded(types, &mut scratch) {
                self.ready.0.with(|ready| ready.insert(key(types), facts));
            }
        }
    }

    /// Let the workers go; what is still waiting is the merge's.
    pub fn close(&self) {
        self.state.with(|state| {
            state.closed = true;
            state.waiting.clear();
        });
        self.changed.notify_all();
    }

    pub fn ready(&self) -> Ready {
        self.ready.clone()
    }
}

/// Closes its queue when dropped, however the reading ends.
struct Close<'q, 'a>(&'q Queue<'a>);
impl Drop for Close<'_, '_> {
    fn drop(&mut self) {
        self.0.close();
    }
}

/// The fewest CodeView bytes worth threads of their own.
const THREADS_MIN_BYTES: usize = 16 << 20;

/// `read`, which offers type streams to the queue it is given, and the facts
/// found meanwhile: on the CPUs that the current pool leaves idle, if those
/// are not few and types are `wanted`.
pub fn beside<'a, T>(wanted: bool, read: impl FnOnce(Option<Arc<Queue<'a>>>) -> T) -> (T, Ready) {
    let link = rayon::current_num_threads();
    let idle = bald_execution::allowed_cpus().saturating_sub(link);
    if !wanted || link == 1 || idle < link / 2 || bald_execution::embedded() {
        return (read(None), Ready::default());
    }
    let queue = Arc::new(Queue::default());
    let result = bald_execution::threads::scope(|threads| {
        let _close = Close(&queue);
        threads.spawn(|| {
            if !queue.wait_for(THREADS_MIN_BYTES) {
                return;
            }
            let pool = rayon::ThreadPoolBuilder::new().num_threads(idle.min(link)).start_handler(|_| {
                bald_execution::lower_thread_priority();
            });
            #[expect(clippy::disallowed_methods, reason = "a root: the type facts' own background pool")]
            let _ = bald_execution::build(pool).map(|pool| bald_par::Par::broadcast(&pool, |_, _| queue.work()));
        });
        read(Some(queue.clone()))
    });
    (result, queue.ready())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn stream(records: usize) -> Vec<u8> {
        let mut bytes = 4u32.to_le_bytes().to_vec();
        for value in 0..records as u32 {
            bytes.extend_from_slice(&[10, 0, 2, 16]);
            bytes.extend_from_slice(&(0x74 + value % 4).to_le_bytes());
            bytes.extend_from_slice(&[12, 0, 1, 0]);
        }
        bytes
    }

    #[test]
    fn reading_goes_on_with_or_without_a_queue() {
        let good = stream(1000);
        for wanted in [false, true] {
            let (given, ready) = beside(wanted, |queue| queue.map(|queue| queue.offer(&good)).is_some());
            // Too little for threads of its own, so nothing was found.
            assert!(wanted || !given);
            assert!(ready.take(&good).is_none());
        }
    }

    #[test]
    fn offered_streams_are_ready_once_and_others_are_left() {
        let (small, good, mut bad) = (stream(2), stream(1000), stream(1000));
        bad.truncate(bad.len() - 1);
        let queue = Queue::default();
        std::thread::scope(|scope| {
            let _close = Close(&queue);
            for _ in 0..3 {
                scope.spawn(|| queue.work());
            }
            for types in [&small, &good, &bad, &good] {
                queue.offer(types);
            }
            assert!(queue.wait_for(good.len() + bad.len()));
            while queue.ready().0.with(|facts| facts.is_empty()) {
                std::thread::yield_now();
            }
        });
        let ready = queue.ready();
        let facts = ready.take(&good).unwrap();
        let expected = embedded(&good, &mut Scratch::default()).unwrap().unwrap();
        assert_eq!(facts.hashes, expected.hashes);
        assert_eq!(facts.records.len(), 1000);
        for types in [&good, &small, &bad] {
            assert!(ready.take(types).is_none());
        }
        assert!(!queue.wait_for(usize::MAX));
        queue.offer(&good);
        assert!(queue.state.with(|state| state.waiting.is_empty()));
    }
}

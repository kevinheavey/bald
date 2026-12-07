//! Worker admission against an external budget, such as an enclosing build's
//! GNU jobserver tokens. Worker 0 of a gated pool always runs. Another worker
//! steals or takes injected work only while it holds a lease, and it returns
//! the lease when it falls asleep. The budget holder adds tokens when the gate
//! asks for more and takes back tokens that stayed unleased.

use std::fmt;
use std::sync::{Condvar, Mutex, MutexGuard};
use std::time::{Duration, Instant};

/// How long a worker waits for a lease before checking that its pool still
/// makes progress without it.
const STALL_CHECK: Duration = Duration::from_millis(50);

/// Shared by every pool built with [`crate::ThreadPoolBuilder::worker_gate`].
pub struct WorkerGate {
    state: Mutex<State>,
    changed: Condvar,
    demand: Box<dyn Fn() + Send + Sync>,
    /// Re-run `demand` this often while a worker waits; for a budget that
    /// is sampled, not pushed.
    poll: Option<Duration>,
}

#[derive(Default)]
struct State {
    /// Tokens from the budget holder.
    tokens: usize,
    /// Leases held by running workers; at most `tokens` unless open.
    leased: usize,
    /// Workers woken for work that found no free token.
    waiting: usize,
    /// When the oldest currently free token became free.
    free_since: Option<Instant>,
    /// Admit every worker; the budget no longer applies.
    open: bool,
    /// Leases taken beyond the budget by the stall check: at most one, and
    /// never more than the current overrun (`leased - tokens`), so it ends
    /// by itself as leases return or the budget grows.
    borrowed: usize,
}

impl State {
    fn free(&self) -> usize {
        self.tokens.saturating_sub(self.leased)
    }

    fn note_free(&mut self) {
        self.borrowed = self.borrowed.min(self.leased.saturating_sub(self.tokens));
        if self.free() == 0 {
            self.free_since = None;
        } else if self.free_since.is_none() {
            self.free_since = Some(Instant::now());
        }
    }
}

impl WorkerGate {
    /// `demand` runs, outside the gate's lock, whenever a woken worker waits
    /// for a token; it should add tokens with [`Self::add_tokens`] if it can.
    pub fn new(demand: impl Fn() + Send + Sync + 'static) -> Self {
        Self { state: Mutex::default(), changed: Condvar::new(), demand: Box::new(demand), poll: None }
    }

    /// As [`Self::new`], but waiting workers also re-run `demand` every
    /// `poll`, so it can refresh a sampled budget with [`Self::set_tokens`].
    pub fn polled(poll: Duration, demand: impl Fn() + Send + Sync + 'static) -> Self {
        Self { poll: Some(poll), ..Self::new(demand) }
    }

    fn lock(&self) -> MutexGuard<'_, State> {
        self.state.lock().unwrap_or_else(|p| p.into_inner())
    }

    /// Tokens the waiting workers need beyond the free ones.
    pub fn wanted(&self) -> usize {
        let state = self.lock();
        if state.open {
            0
        } else {
            state.waiting.saturating_sub(state.free())
        }
    }

    /// Tokens held now.
    pub fn tokens(&self) -> usize {
        self.lock().tokens
    }

    /// Add tokens taken from the budget and wake workers waiting for one.
    pub fn add_tokens(&self, count: usize) {
        if count == 0 {
            return;
        }
        let mut state = self.lock();
        state.tokens += count;
        state.note_free();
        drop(state);
        self.changed.notify_all();
    }

    /// Set the budget directly (for a budget that is not a token pool, such
    /// as idle CPUs). Lowering it admits no new leases until running workers
    /// sleep below it.
    pub fn set_tokens(&self, tokens: usize) {
        let mut state = self.lock();
        if state.open || state.tokens == tokens {
            return;
        }
        let raised = tokens > state.tokens;
        state.tokens = tokens;
        state.note_free();
        drop(state);
        if raised {
            self.changed.notify_all();
        }
    }

    /// Leases held now.
    pub fn leased(&self) -> usize {
        self.lock().leased
    }

    /// Remove tokens that stayed free for `idle`, for return to the budget.
    /// Otherwise, how long until the oldest free token qualifies.
    pub fn take_idle(&self, idle: Duration) -> Result<usize, Option<Duration>> {
        let mut state = self.lock();
        let Some(since) = state.free_since else { return Err(None) };
        let elapsed = since.elapsed();
        if elapsed < idle {
            return Err(Some(idle - elapsed));
        }
        let free = state.free();
        state.tokens -= free;
        state.free_since = None;
        Ok(free)
    }

    /// Admit every worker from now on and hand back all tokens.
    pub fn open(&self) -> usize {
        let mut state = self.lock();
        state.open = true;
        let tokens = std::mem::take(&mut state.tokens);
        state.free_since = None;
        drop(state);
        self.changed.notify_all();
        tokens
    }

    pub(super) fn try_lease(&self) -> bool {
        let mut state = self.lock();
        if state.open {
            return true;
        }
        if state.free() == 0 {
            return false;
        }
        state.leased += 1;
        state.note_free();
        true
    }

    pub(super) fn release(&self) {
        let mut state = self.lock();
        if !state.open {
            state.leased -= 1;
            state.note_free();
        }
        let waiting = state.waiting > 0;
        drop(state);
        // A freed token is for a worker that already waits for one.
        if waiting {
            self.changed.notify_all();
        }
    }

    /// Wait for a lease, or until `stop` holds (checked after each wake).
    /// Returns whether this worker now holds a lease. Every [`STALL_CHECK`]
    /// the waiter asks `stalled`; when it says the pool made no progress
    /// since the last check, the worker takes a lease beyond the budget (one
    /// at a time per gate), so work that only a gated worker could run never
    /// waits forever.
    pub(super) fn wait_lease(&self, stop: impl Fn() -> bool, mut stalled: impl FnMut() -> bool) -> bool {
        self.lock().waiting += 1;
        (self.demand)();
        let mut state = self.lock();
        let mut since_check = Instant::now();
        let leased = loop {
            if state.open {
                break true;
            }
            if state.free() > 0 {
                state.leased += 1;
                state.note_free();
                break true;
            }
            if stop() {
                break false;
            }
            if since_check.elapsed() >= STALL_CHECK {
                since_check = Instant::now();
                // One borrowed lease at a time: one more worker is enough to
                // run what a blocked worker 0 waits for, and it bounds the
                // overrun when worker 0 is only in one long job.
                if stalled() && state.borrowed == 0 {
                    state.borrowed = 1;
                    state.leased += 1;
                    break true;
                }
            }
            let wait = self.poll.unwrap_or(STALL_CHECK).min(STALL_CHECK);
            let (next, timeout) = self.changed.wait_timeout(state, wait).unwrap_or_else(|p| p.into_inner());
            state = if timeout.timed_out() && self.poll.is_some() {
                drop(next);
                (self.demand)();
                self.lock()
            } else {
                next
            };
        };
        state.waiting -= 1;
        leased
    }

    /// For threads outside a pool (such as output preparation helpers):
    /// lease a token, waiting at most `timeout`. The wait counts as demand.
    pub fn lease_for(&self, timeout: Duration) -> bool {
        if self.try_lease() {
            return true;
        }
        let deadline = Instant::now() + timeout;
        self.lock().waiting += 1;
        (self.demand)();
        let mut state = self.lock();
        let leased = loop {
            if state.open {
                break true;
            }
            if state.free() > 0 {
                state.leased += 1;
                state.note_free();
                break true;
            }
            let Some(left) = deadline.checked_duration_since(Instant::now()).filter(|left| !left.is_zero()) else {
                break false;
            };
            state = self.changed.wait_timeout(state, left).unwrap_or_else(|p| p.into_inner()).0;
        };
        state.waiting -= 1;
        leased
    }

    /// Return a lease taken with [`Self::lease_for`].
    pub fn release_lease(&self) {
        self.release();
    }

    /// Wake waiters to re-check `stop`.
    pub(super) fn notify(&self) {
        drop(self.lock());
        self.changed.notify_all();
    }
}

impl fmt::Debug for WorkerGate {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let state = self.lock();
        f.debug_struct("WorkerGate")
            .field("tokens", &state.tokens)
            .field("leased", &state.leased)
            .field("waiting", &state.waiting)
            .field("open", &state.open)
            .finish()
    }
}

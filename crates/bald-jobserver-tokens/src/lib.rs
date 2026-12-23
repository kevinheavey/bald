//! The GNU jobserver client's token bookkeeping: which bytes the link holds,
//! when they go back, and how shutdown returns every one. The client
//! implements [`Jobserver`] over its pipe and Rayon's worker gate; the Loom
//! test implements it over a byte queue and the gate's count contract.

use std::cell::Cell;
use std::io::ErrorKind;
use std::time::{Duration, Instant};

/// Free tokens go back to the build after this long unleased: longer than
/// the gaps between a link's parallel bursts, shorter than its serial phases.
pub const IDLE_RETURN: Duration = Duration::from_millis(2);

/// How long to wait for room in the pipe before giving tokens up.
const FULL: Duration = Duration::from_secs(1);

#[derive(Default)]
pub struct State {
    /// Bytes read from the jobserver; each is written back unchanged.
    pub tokens: Vec<u8>,
    pub peak: usize,
    pub stopped: bool,
}

impl State {
    pub fn record(&mut self, token: u8) {
        self.tokens.push(token);
        self.peak = self.peak.max(self.tokens.len());
    }

    pub fn detach(&mut self, count: usize) -> Vec<u8> {
        self.tokens.split_off(self.tokens.len() - count)
    }

    pub fn drain(&mut self) -> Vec<u8> {
        std::mem::take(&mut self.tokens)
    }
}

/// A jobserver connection: the token state's lock, the worker gate's
/// counts and the pipe. The provided methods move tokens between them.
pub trait Jobserver: Sync {
    fn with_state<R>(&self, f: impl FnOnce(&mut State) -> R + Send) -> R;
    /// Tokens the gate's waiting workers want.
    fn wanted(&self) -> usize;
    fn add_tokens(&self, count: usize);
    /// Take back tokens unleased for `idle`; otherwise how long until one may be.
    fn take_idle(&self, idle: Duration) -> Result<usize, Option<Duration>>;
    /// End budget accounting: every worker may run.
    fn open_gate(&self);
    /// Wake the helper thread.
    fn signal(&self);
    /// Bytes waiting in the pipe.
    fn queued(&self) -> usize;
    fn read_token(&self) -> Result<Option<u8>, ErrorKind>;
    fn write_token(&self, token: u8) -> Result<(), ErrorKind>;
    /// Wait until the pipe has room, or a while.
    fn wait_writable(&self);

    fn shutdown(&self, join: impl FnOnce()) {
        self.with_state(|state| state.stopped = true);
        self.signal();
        // The helper can still own a read or an idle batch outside the
        // lock. Join before opening the gate or returning the remainder.
        join();
        self.open_gate();
        let tokens = self.with_state(State::drain);
        self.give_back(&tokens);
    }

    /// Read as many tokens as waiting workers want, without blocking.
    fn take_available(&self) {
        self.with_state(|state| {
            if state.stopped {
                return;
            }
            let mut taken = 0;
            while taken < self.wanted() {
                match self.read_token() {
                    Ok(Some(token)) => {
                        state.record(token);
                        taken += 1;
                        // A free token lowers `wanted` for the next read.
                        self.add_tokens(1);
                    }
                    Err(ErrorKind::Interrupted) => {}
                    _ => break,
                }
            }
        });
    }

    /// The helper's reads from a blocking description: one token at a time
    /// while workers want them and the pipe shows one, without the state
    /// lock, so shutdown can stop a read that lost its token to another
    /// process. Interrupted reads end the round.
    fn take_queued(&self) {
        while self.wanted() > 0 && self.queued() > 0 && !self.with_state(|state| state.stopped) {
            let Ok(Some(token)) = self.read_token() else { return };
            // Cancellation may already have set stopped. The successful
            // read still transferred ownership, so always record it.
            self.with_state(|state| state.record(token));
            self.add_tokens(1);
        }
    }

    /// Return tokens that stayed unleased; how long until the next check.
    fn return_idle(&self) -> Option<Duration> {
        let idle = self.with_state(|state| match self.take_idle(IDLE_RETURN) {
            Ok(count) => Ok(state.detach(count)),
            // Leased tokens can come free while the helper sleeps.
            Err(wait) => Err((!state.tokens.is_empty()).then(|| wait.unwrap_or(IDLE_RETURN))),
        });
        match idle {
            Ok(tokens) => {
                self.give_back(&tokens);
                Some(IDLE_RETURN)
            }
            Err(next) => next,
        }
    }

    fn give_back(&self, tokens: &[u8]) {
        // Linux counts a pipe's room in whole pages, so one that was full may
        // have none for tokens just taken from it. If the build reads nothing
        // it has tens of thousands left, and does not miss these.
        let waiting: Cell<Option<Instant>> = Cell::new(None);
        let full = || waiting.get().is_some_and(|since| since.elapsed() > FULL);
        send_tokens(
            tokens,
            &mut |token| self.write_token(token).map_err(|error| if full() { ErrorKind::TimedOut } else { error }),
            &mut || {
                waiting.set(waiting.get().or_else(|| Some(Instant::now())));
                self.wait_writable();
            },
        );
    }
}

pub fn send_tokens(tokens: &[u8], write: &mut impl FnMut(u8) -> Result<(), ErrorKind>, wait: &mut impl FnMut()) {
    for &token in tokens {
        // The pipe normally has room for every token the build issued.
        while let Err(error) = write(token) {
            if !matches!(error, ErrorKind::Interrupted | ErrorKind::WouldBlock) {
                break;
            }
            wait();
        }
    }
}

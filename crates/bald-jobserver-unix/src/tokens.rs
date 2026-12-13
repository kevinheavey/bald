/// Free tokens go back to the build after this long unleased: longer than
/// the gaps between a link's parallel bursts, shorter than its serial phases.
const IDLE_RETURN: Duration = Duration::from_millis(2);

#[derive(Default)]
struct State {
    /// Bytes read from the jobserver; each is written back unchanged.
    tokens: Vec<u8>,
    peak: usize,
    stopped: bool,
}

impl State {
    fn record(&mut self, token: u8) {
        self.tokens.push(token);
        self.peak = self.peak.max(self.tokens.len());
    }

    fn detach(&mut self, count: usize) -> Vec<u8> {
        self.tokens.split_off(self.tokens.len() - count)
    }

    fn drain(&mut self) -> Vec<u8> {
        std::mem::take(&mut self.tokens)
    }
}

impl Shared {
    fn shutdown(&self, join: impl FnOnce()) {
        self.state.with(|state| state.stopped = true);
        self.signal();
        // The helper can still own a read or an idle batch outside the
        // lock. Join before opening the gate or returning the remainder.
        join();
        self.gate.open();
        let tokens = self.state.with(State::drain);
        self.give_back(&tokens);
    }

    /// Read as many tokens as waiting workers want, without blocking.
    fn take_available(&self) {
        self.state.with(|state| {
            if state.stopped {
                return;
            }
            let mut taken = 0;
            while taken < self.gate.wanted() {
                match self.read_token() {
                    Ok(Some(token)) => {
                        state.record(token);
                        taken += 1;
                        // A free token lowers `wanted` for the next read.
                        self.gate.add_tokens(1);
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
        while self.gate.wanted() > 0 && self.queued() > 0 && !self.state.with(|state| state.stopped) {
            let Ok(Some(token)) = self.read_token() else { return };
            // Cancellation may already have set stopped. The successful
            // read still transferred ownership, so always record it.
            self.state.with(|state| state.record(token));
            self.gate.add_tokens(1);
        }
    }

    /// Return tokens that stayed unleased; how long until the next check.
    fn return_idle(&self) -> Option<Duration> {
        let idle = self.state.with(|state| match self.gate.take_idle(IDLE_RETURN) {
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
        send_tokens(tokens, |token| self.write_token(token), || self.wait_writable());
    }
}

fn send_tokens(tokens: &[u8], mut write: impl FnMut(u8) -> Result<(), ErrorKind>, mut wait: impl FnMut()) {
    for &token in tokens {
        // The pipe has room for every token the build issued.
        while let Err(error) = write(token) {
            if error != ErrorKind::Interrupted && error != ErrorKind::WouldBlock {
                break;
            }
            wait();
        }
    }
}

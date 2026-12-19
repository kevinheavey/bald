//! Run the real token transfers against a byte queue and the gate's count
//! contract. The native tests cover the actual Rayon gate, FIFO and poll.
#![cfg(all(target_os = "linux", target_arch = "x86_64", not(kani)))]

use bald_jobserver_tokens::{IDLE_RETURN, Jobserver, State};
use loom::sync::{Arc, Mutex};
use loom::thread;
use std::collections::VecDeque;
use std::io::ErrorKind;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Duration;

trait With<T> {
    fn with<R>(&self, f: impl FnOnce(&mut T) -> R) -> R;
}

impl<T> With<T> for Mutex<T> {
    fn with<R>(&self, f: impl FnOnce(&mut T) -> R) -> R {
        f(&mut self.lock().unwrap())
    }
}

// One request beyond the leased budget. Free tokens are old enough
// to return immediately. Opening the gate ends all budget accounting.
struct Budget {
    tokens: usize,
    leased: usize,
    opened: Option<usize>,
}

struct Gate(Mutex<Budget>);

impl Gate {
    fn wanted(&self) -> usize {
        self.0.with(|g| usize::from(g.opened.is_none() && g.tokens == g.leased))
    }

    fn add_tokens(&self, count: usize) {
        self.0.with(|g| {
            assert!(g.opened.is_none());
            g.tokens += count;
        });
    }

    fn take_idle(&self, _: Duration) -> Result<usize, Option<Duration>> {
        self.0.with(|g| {
            assert!(g.opened.is_none());
            let free = g.tokens - g.leased;
            g.tokens = g.leased;
            if free == 0 { Err(None) } else { Ok(free) }
        })
    }

    fn open(&self) {
        self.0.with(|g| {
            assert!(g.opened.is_none());
            g.opened = Some(std::mem::take(&mut g.tokens));
        });
    }
}

#[derive(Default)]
struct Pipe {
    bytes: VecDeque<u8>,
    reads: usize,
    writes: usize,
    signalled: bool,
    late_read: bool,
}

struct Shared {
    state: Mutex<State>,
    gate: Gate,
    pipe: Mutex<Pipe>,
}

impl Jobserver for Shared {
    fn with_state<R>(&self, f: impl FnOnce(&mut State) -> R + Send) -> R {
        self.state.with(f)
    }

    fn wanted(&self) -> usize {
        self.gate.wanted()
    }

    fn add_tokens(&self, count: usize) {
        self.gate.add_tokens(count);
    }

    fn take_idle(&self, idle: Duration) -> Result<usize, Option<Duration>> {
        self.gate.take_idle(idle)
    }

    fn open_gate(&self) {
        self.gate.open();
    }

    fn signal(&self) {
        self.pipe.with(|p| p.signalled = true);
    }

    fn queued(&self) -> usize {
        self.pipe.with(|p| p.bytes.len())
    }

    fn read_token(&self) -> Result<Option<u8>, ErrorKind> {
        self.pipe.with(|p| {
            if let Some(byte) = p.bytes.pop_front() {
                p.reads += 1;
                p.late_read |= p.signalled;
                Ok(Some(byte))
            } else {
                Err(ErrorKind::WouldBlock)
            }
        })
    }

    fn write_token(&self, token: u8) -> Result<(), ErrorKind> {
        self.pipe.with(|p| {
            p.bytes.push_back(token);
            p.writes += 1;
        });
        Ok(())
    }

    fn wait_writable(&self) {
        unreachable!("the pipe has room for every token issued")
    }
}

impl Shared {
    fn new(held: &[u8], queued: &[u8]) -> Arc<Self> {
        let state = State { tokens: held.to_vec(), peak: held.len(), stopped: false };
        let budget = Budget { tokens: held.len(), leased: 1, opened: None };
        let pipe = Pipe { bytes: queued.iter().copied().collect(), ..Pipe::default() };
        Arc::new(Self { state: Mutex::new(state), gate: Gate(Mutex::new(budget)), pipe: Mutex::new(pipe) })
    }

    fn check(&self, initially_held: usize) -> (usize, bool) {
        self.state.with(|s| assert!(s.stopped && s.tokens.is_empty()));
        let drained = self.gate.0.with(|g| {
            assert_eq!(g.tokens, 0);
            g.opened.unwrap()
        });
        self.pipe.with(|p| {
            // Both scenarios start with one lease. Only the second starts
            // with a free byte, which must leave before it can be read.
            assert_eq!(drained, 1 + p.reads);
            assert!(p.signalled);
            assert_eq!(p.writes, initially_held + p.reads);
            p.bytes.make_contiguous().sort_unstable();
            assert_eq!(p.bytes, [0, 255]);
            (p.reads, p.late_read)
        })
    }
}

fn explore(scenario: impl Fn() -> usize + Send + Sync + 'static) -> [usize; 3] {
    let counts = std::sync::Arc::new([const { AtomicUsize::new(0) }; 3]);
    let witness = counts.clone();
    let mut model = loom::model::Builder::new();
    model.max_threads = 3;
    model.max_permutations = None;
    model.max_duration = None;
    model.preemption_bound = None;
    model.checkpoint_file = None;
    model.check(move || {
        witness[scenario()].fetch_add(1, Ordering::Relaxed);
    });
    counts.each_ref().map(|n| n.load(Ordering::Relaxed))
}

#[test]
fn shutdown_includes_a_read_that_finishes_after_stop() {
    let counts = explore(|| {
        let shared = Shared::new(&[0], &[255]);
        let reader = shared.clone();
        let helper = thread::spawn(move || reader.take_queued());
        shared.shutdown(|| helper.join().unwrap());
        let (reads, late) = shared.check(1);
        reads + usize::from(late)
    });
    eprintln!("No read, read before signal, read after signal: {counts:?}");
    assert!(!counts.contains(&0));
}

#[test]
fn shutdown_races_with_idle_return_and_new_demand() {
    let counts = explore(|| {
        let shared = Shared::new(&[0, 255], &[]);
        let idle = shared.clone();
        let helper = thread::spawn(move || idle.return_idle());
        let demand = shared.clone();
        let worker = thread::spawn(move || demand.take_available());
        shared.shutdown(|| assert_eq!(helper.join().unwrap(), Some(IDLE_RETURN)));
        worker.join().unwrap();
        let (reads, late) = shared.check(2);
        assert!(!late);
        reads
    });
    eprintln!("Idle token left in pipe or reacquired: {counts:?}");
    assert!(counts[0] > 0 && counts[1] > 0 && counts[2] == 0);
}

// The driver adds only the state machine from the pinned Rattle source.
// The logical payload lets Loom check conflicting non-atomic accesses.
// It models neither pointer representation nor panic/unwinding.
use loom::cell::UnsafeCell;
use loom::sync::Arc;
use loom::sync::atomic::{
    AtomicU32,
    Ordering::{AcqRel, Acquire},
};
use loom::thread;
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};

struct Once {
    state: AtomicU32,
}

// Insert Once implementation here.

#[derive(Copy, Clone)]
enum Member {
    Seed(u32),
    Value(u32, u32),
}

struct Slot {
    once: Once,
    member: UnsafeCell<Member>,
}

impl Slot {
    fn new() -> Self {
        Self { once: Once { state: AtomicU32::new(NEW) }, member: UnsafeCell::new(Member::Seed(31)) }
    }

    fn value(&self) -> u32 {
        self.member.with(|p| match unsafe { *p } {
            Member::Seed(_) => panic!("completion exposed seed"),
            Member::Value(id, check) => {
                assert_eq!(check, 31 * id);
                id
            }
        })
    }

    fn get(&self) -> Option<u32> {
        self.once.is_completed().then(|| self.value())
    }

    fn get_or_init(&self, id: u32) -> u32 {
        // OnceFlag::call_once also has a fast path. Its blocking section
        // prevents parallel work in the initializer, which does none here.
        if !self.once.is_completed() {
            self.once.call_once(|| {
                let seed = self.member.with(|p| match unsafe { *p } {
                    Member::Seed(seed) => seed,
                    Member::Value(..) => panic!("second initializer"),
                });
                self.member.with_mut(|p| unsafe { *p = Member::Value(id, seed * id) });
            });
        }
        self.value()
    }
}

// Ordinary counters collect witnesses across executions. They do not
// participate in the modeled ordering or affect the code under test.
static ATTEMPTS: AtomicUsize = AtomicUsize::new(0);
static WITNESSES: AtomicUsize = AtomicUsize::new(0);

fn explore(contend: bool) {
    ATTEMPTS.store(0, Relaxed);
    WITNESSES.store(0, Relaxed);
    // Include the normal schedule as well as a yield after spawning.
    for give_way in [false, true] {
        loom::model(move || {
            ATTEMPTS.fetch_add(1, Relaxed);
            let here = Arc::new(Slot::new());
            let there = here.clone();
            let other = thread::spawn(move || there.get_or_init(1));
            if give_way {
                thread::yield_now();
            }
            if contend {
                let winner = here.get_or_init(2);
                assert_eq!(other.join().unwrap(), winner);
                assert_eq!(here.get(), Some(winner));
                WITNESSES.fetch_or(winner as usize, Relaxed);
            } else {
                let observed = here.get();
                assert!(observed.is_none() || observed == Some(1));
                WITNESSES.fetch_or(if observed.is_none() { 1 } else { 2 }, Relaxed);
                assert_eq!(other.join().unwrap(), 1);
                assert_eq!(here.get(), Some(1));
            }
        });
    }
    assert_eq!(WITNESSES.load(Relaxed), if contend { 15 } else { 3 }, "contend = {contend}");
    println!("{} {}", if contend { "contenders" } else { "observer" }, ATTEMPTS.load(Relaxed));
}

fn main() {
    explore(false);
    explore(true);
}

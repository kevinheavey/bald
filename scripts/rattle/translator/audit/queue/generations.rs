//! Deterministically suspend a thief in the reviewed Rust port. Use only
//! harmless raw pointer tags. No pointer read from a job is dereferenced.
use crossbeam_deque::{PAUSE, Steal, Worker};
use std::sync::atomic::Ordering::SeqCst;

static TAGS: [u8; 300] = [0; 300];

#[derive(Debug, PartialEq, Eq)]
#[repr(C)]
struct Pair(*const u8, *const u8);

// SAFETY: the two words are initialized pointers to static data, with
// neither padding nor ownership. Even a mismatched pair is valid data.
unsafe impl Send for Pair {}
unsafe impl crossbeam_deque::JobWords for Pair {}
const _: () = assert!(std::mem::size_of::<Pair>() == 16 && std::mem::align_of::<Pair>() == 8);

fn tag(i: usize) -> Pair {
    let p = &raw const TAGS[i];
    Pair(p, p)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Op {
    One,
    Batch,
    BatchPop,
}

fn trial(lifo: bool, op: Op, stop: u8, advances: usize, renew: bool) -> &'static str {
    let q = if lifo { Worker::new_lifo() } else { Worker::new_fifo() };
    q.push(tag(0));
    let thief = q.stealer();
    PAUSE.store(stop, SeqCst);
    let stealing = std::thread::spawn(move || {
        let dest = Worker::new_fifo();
        let result = match op {
            Op::One => thief.steal(),
            Op::Batch => match thief.steal_batch(&dest) {
                Steal::Success(()) => Steal::Success(dest.pop().unwrap()),
                Steal::Retry => Steal::Retry,
                Steal::Empty => Steal::Empty,
            },
            Op::BatchPop => thief.steal_batch_and_pop(&dest),
        };
        assert!(dest.is_empty());
        result
    });
    while PAUSE.load(SeqCst) != 3 {
        std::thread::yield_now();
    }
    for i in 0..advances {
        assert_eq!(q.pop(), Some(tag(i)));
        q.push(tag(i + 1));
    }
    if renew {
        q.refresh_buffer();
    }
    PAUSE.store(4, SeqCst);
    let outcome = match stealing.join().unwrap() {
        Steal::Retry => {
            assert_eq!(q.pop(), Some(tag(advances)));
            "retry"
        }
        Steal::Success(observed) => {
            if observed == tag(advances) {
                "current"
            } else if observed == tag(0) {
                "stale"
            } else {
                assert_eq!(observed, Pair(tag(0).0, tag(advances).1));
                "mixed"
            }
        }
        Steal::Empty => panic!("original item was published"),
    };
    assert!(q.pop().is_none());
    outcome
}

fn main() {
    for lifo in [false, true] {
        for op in [Op::One, Op::Batch, Op::BatchPop] {
            for stop in [1, 2] {
                for changes in [0, 1, 64, 128, 255, 256, 257] {
                    for renew in [false, true] {
                        let outcome = trial(lifo, op, stop, changes, renew);
                        println!("{lifo} {op:?} {stop} {changes} {renew} {outcome}");
                    }
                }
            }
        }
    }
}

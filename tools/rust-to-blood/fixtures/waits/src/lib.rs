//! `Condvar` with a lock that no other thread has.
use std::sync::{Condvar, Mutex, PoisonError};
struct Lock<T>(Mutex<T>);
struct Signal(Condvar);
impl Signal {
    fn wait_while<T, R>(
        &self,
        lock: &Lock<T>,
        mut condition: impl FnMut(&mut T) -> bool + Send,
        f: impl FnOnce(&mut T) -> R + Send,
    ) -> R {
        let guard = lock.0.lock().unwrap_or_else(PoisonError::into_inner);
        let mut guard = self.0.wait_while(guard, |value| condition(value)).unwrap_or_else(PoisonError::into_inner);
        f(&mut guard)
    }
}
struct Turnstile {
    busy: Lock<bool>,
    freed: Signal,
}
impl Turnstile {
    fn new() -> Self {
        Turnstile { busy: Lock(Mutex::new(false)), freed: Signal(Condvar::new()) }
    }
    fn hold<R>(&self, f: impl FnOnce() -> R) -> R {
        self.freed.wait_while(&self.busy, |busy| *busy, |busy| *busy = true);
        let done = f();
        *self.busy.0.lock().unwrap() = false;
        self.freed.0.notify_one();
        done
    }
}
#[test]
fn a_turn_at_a_time() {
    let turns = Turnstile::new();
    let mut held = Vec::new();
    assert_eq!(
        turns.hold(|| {
            held.push(1);
            5
        }),
        5
    );
    turns.hold(|| held.push(2));
    assert_eq!(held, [1, 2]);
    assert!(!*turns.busy.0.lock().unwrap());
}
#[test]
fn what_the_condition_changes() {
    let queue = Lock(Mutex::new(vec![3u32, 4]));
    let signal = Signal(Condvar::new());
    let mut asked = 0;
    let first = signal.wait_while(
        &queue,
        |queue| {
            asked += 1;
            queue.push(9);
            queue.is_empty()
        },
        |queue| queue.remove(0),
    );
    signal.0.notify_all();
    assert_eq!((first, asked), (3, 1));
    assert_eq!(*queue.0.lock().unwrap(), [4, 9]);
}
#[test]
fn a_name_for_the_guard() {
    let (lock, signal) = (Mutex::new(1), Condvar::new());
    {
        let first = lock.lock().unwrap();
        let mut second = signal.wait_while(first, |x| *x > 1).unwrap();
        *second += 2;
    }
    assert_eq!(*lock.lock().unwrap(), 3);
}

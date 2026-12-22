//! Threads on WASI, each with its own stack and thread-locals.
use std::cell::RefCell;
use std::sync::{Arc, Barrier, Mutex, mpsc};
use std::thread;

thread_local!(static SEEN: RefCell<Vec<usize>> = const { RefCell::new(Vec::new()) });

fn main() {
    let total = Arc::new(Mutex::new(0usize));
    let barrier = Arc::new(Barrier::new(4));
    let (send, receive) = mpsc::channel();
    let threads: Vec<_> = (0..4)
        .map(|id| {
            let (total, barrier, send) = (total.clone(), barrier.clone(), send.clone());
            thread::spawn(move || {
                barrier.wait();
                for i in 0..1000 {
                    SEEN.with_borrow_mut(|seen| seen.push(i * id));
                    *total.lock().unwrap() += 1;
                }
                let sum: usize = SEEN.with_borrow(|seen| seen.iter().sum());
                send.send((id, sum)).unwrap();
                sum
            })
        })
        .collect();
    drop(send);
    let sums: Vec<_> = threads.into_iter().map(|t| t.join().unwrap()).collect();
    let mut sent: Vec<_> = receive.iter().collect();
    sent.sort();
    println!("{} {sums:?} {sent:?}", total.lock().unwrap());
    println!("main {}", SEEN.with_borrow(Vec::len));
}

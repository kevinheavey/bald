//! A Rust program that uses much of the standard library.
use std::backtrace::Backtrace;
use std::cell::RefCell;
use std::collections::{BTreeMap, HashMap};
use std::fmt::Write;
use std::panic;
use std::sync::{Arc, LazyLock, Mutex, mpsc};
use std::thread;

struct Loud(&'static str);

impl Drop for Loud {
    fn drop(&mut self) {
        println!("drop {}", self.0);
    }
}

thread_local! {
    static SEEN: RefCell<Vec<u32>> = const { RefCell::new(Vec::new()) };
    static LAST: Loud = const { Loud("thread-local") };
}

static SQUARES: LazyLock<Vec<u64>> = LazyLock::new(|| (0..10).map(|n| n * n).collect());

trait Shape {
    fn area(&self) -> f64;
}

struct Circle(f64);
struct Square(f64);

impl Shape for Circle {
    fn area(&self) -> f64 {
        std::f64::consts::PI * self.0.powi(2)
    }
}

impl Shape for Square {
    fn area(&self) -> f64 {
        self.0 * self.0
    }
}

#[inline(never)]
fn recognizable_function() -> String {
    std::hint::black_box(Backtrace::force_capture().to_string())
}

fn main() {
    let words: HashMap<_, _> = ["one", "three", "five"].iter().map(|w| (*w, w.len())).collect();
    println!("{:?}", words.iter().collect::<BTreeMap<_, _>>());

    let shapes: [Box<dyn Shape>; 2] = [Box::new(Circle(1.5)), Box::new(Square(2.0))];
    let mut text = String::new();
    for shape in &shapes {
        write!(text, "{:.3} ", shape.area()).unwrap();
    }
    println!("{}{}", text, SQUARES.iter().sum::<u64>());

    let total = Arc::new(Mutex::new(0));
    let (sender, receiver) = mpsc::channel();
    for n in 1..=4 {
        let (total, sender) = (total.clone(), sender.clone());
        let worker = thread::spawn(move || {
            SEEN.with_borrow_mut(|seen| seen.push(n));
            *total.lock().unwrap() += n;
            sender.send(SEEN.with_borrow(Vec::len)).unwrap();
        });
        worker.join().unwrap();
    }
    drop(sender);
    println!("{} {:?}", total.lock().unwrap(), receiver.iter().collect::<Vec<_>>());
    thread::spawn(|| LAST.with(|last| println!("use {}", last.0))).join().unwrap();

    panic::set_hook(Box::new(|info| println!("panicked: {}", info.payload_as_str().unwrap_or("?"))));
    let caught = panic::catch_unwind(|| {
        let _loud = Loud("while unwinding");
        let empty: &[u8] = std::hint::black_box(&[]);
        empty[0]
    });
    println!("caught {}", caught.is_err());
    println!("{:?}", "x7".trim_start_matches('x').parse::<i32>().map_err(|e| e.to_string()));
    println!("{:?}", std::env::args().skip(1).collect::<Vec<_>>());
    println!("{:?}", std::fs::read("does not exist").map_err(|e| e.kind()));
    println!("named {}", recognizable_function().contains("recognizable_function"));
    std::process::exit(17);
}

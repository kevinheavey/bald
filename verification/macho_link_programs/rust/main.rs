use std::cell::Cell;
use std::collections::{BTreeMap, HashMap};
use std::sync::{mpsc, Arc, Mutex};
thread_local! { static DEPTH: Cell<i32> = const { Cell::new(2) }; }
trait Speak { fn speak(&self) -> String; }
struct Dog(String);
impl Speak for Dog { fn speak(&self) -> String { format!("{} woof", self.0) } }
impl Drop for Dog { fn drop(&mut self) { println!("drop {}", self.0); } }
fn deep(n: u32) -> u32 { let _d = Dog(format!("d{n}")); if n == 0 { panic!("bottom") } deep(n - 1) + 1 }
fn main() {
    std::panic::set_hook(Box::new(|i| println!("hook {}", i.location().unwrap().line() > 0)));
    let mut count = HashMap::new();
    for w in "a b a c a".split(' ') { *count.entry(w).or_insert(0) += 1; }
    println!("{:?}", count.into_iter().collect::<BTreeMap<_, _>>());
    let total = Arc::new(Mutex::new(0));
    let (send, receive) = mpsc::channel();
    let threads: Vec<_> = (0..4).map(|i| {
        let (total, send) = (total.clone(), send.clone());
        std::thread::spawn(move || { DEPTH.set(DEPTH.get() + i); *total.lock().unwrap() += DEPTH.get(); send.send(i).unwrap(); })
    }).collect();
    for t in threads { t.join().unwrap(); }
    println!("{} {} {}", total.lock().unwrap(), DEPTH.get(), receive.try_iter().sum::<i32>());
    let all: Vec<Box<dyn Speak>> = vec![Box::new(Dog("rex".into()))];
    println!("{} {:.3}", all[0].speak(), 2f64.sqrt());
    drop(all);
    let e = std::panic::catch_unwind(|| deep(2)).unwrap_err();
    println!("{:?} {}", e.downcast_ref::<&str>(), "12x".parse::<i32>().is_err());
    std::process::exit(8);
}

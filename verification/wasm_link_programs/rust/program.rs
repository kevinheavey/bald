//! Ordinary Rust on WASI: collections, formatting, traits, files and a panic.
use std::collections::{BTreeMap, HashMap};
use std::fmt::Display;
use std::io::Write;

trait Shape {
    fn area(&self) -> f64;
}
struct Square(f64);
struct Circle(f64);
impl Shape for Square {
    fn area(&self) -> f64 {
        self.0 * self.0
    }
}
impl Shape for Circle {
    fn area(&self) -> f64 {
        std::f64::consts::PI * self.0.powi(2)
    }
}
struct Loud(&'static str);
impl Drop for Loud {
    fn drop(&mut self) {
        println!("drop {}", self.0);
    }
}
thread_local!(static LOCAL: std::cell::Cell<u32> = const { std::cell::Cell::new(5) });
static WORDS: [&str; 4] = ["pear", "apple", "fig", "apple"];

fn join<T: Display>(items: impl Iterator<Item = T>) -> String {
    items.map(|i| i.to_string()).collect::<Vec<_>>().join(",")
}

fn main() {
    let mut counts = HashMap::new();
    for word in WORDS {
        *counts.entry(word).or_insert(0) += 1;
    }
    let sorted: BTreeMap<_, _> = counts.into_iter().collect();
    println!("{sorted:?}");
    let shapes: Vec<Box<dyn Shape>> = vec![Box::new(Square(1.5)), Box::new(Circle(2.0))];
    println!("{}", join(shapes.iter().map(|s| (s.area() * 100.0).round())));
    println!("{:>8}|{:<6}|{:#x}|{:.3}", "right", "left", 48879, 2f64.sqrt());
    LOCAL.with(|l| l.set(l.get() * 2));
    println!("local {}", LOCAL.with(std::cell::Cell::get));
    println!("arguments {:?} {:?}", std::env::args().skip(1).collect::<Vec<_>>(), std::env::var("CORPUS"));
    std::fs::File::create("/work/scratch.txt").unwrap().write_all(b"kept").unwrap();
    println!("file {}", std::fs::read_to_string("/work/scratch.txt").unwrap());
    std::fs::remove_file("/work/scratch.txt").unwrap();
    println!("parse {:?} {}", "12x".parse::<i32>().is_err(), i64::MAX.wrapping_add(2));
    let _loud = Loud("local");
    drop(Loud("early"));
    if std::env::args().count() > 2 {
        std::process::exit(3);
    }
    // The target aborts on a panic, which is a trap.
    let empty: Vec<i32> = Vec::new();
    println!("{}", empty[std::env::args().count()]);
}

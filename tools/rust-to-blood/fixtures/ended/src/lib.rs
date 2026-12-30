//! What a statement makes ends with it, also after a lock and in functions that are written out in
//! their caller.
use std::cell::{Cell, RefCell};
use std::sync::Mutex;

/// Notes when it is dropped.
pub struct Noted<'a>(&'a Cell<u32>, u32);
impl Noted<'_> {
    fn value(&self) -> u32 {
        self.1
    }
}
impl Drop for Noted<'_> {
    fn drop(&mut self) {
        note(self.0, self.1);
    }
}
fn note(log: &Cell<u32>, digit: u32) {
    log.set(log.get() * 10 + digit);
}

pub fn after_a_lock(log: &Cell<u32>, sum: &Mutex<u32>) {
    let mut guard = sum.lock().unwrap();
    *guard += Noted(log, 1).value();
    note(log, 2);
    let more = Noted(log, 3).value();
    note(log, 4);
    *guard += more;
}

fn items<'a>(log: &'a Cell<u32>, list: &'a [u32]) -> impl Iterator<Item = u32> + 'a {
    let more = Noted(log, 1).value();
    note(log, 2);
    list.iter().map(move |x| x + more)
}
fn place<'a>(log: &Cell<u32>, list: &'a mut [u32]) -> &'a mut u32 {
    let at = Noted(log, 1).value();
    note(log, 2);
    &mut list[at as usize]
}
fn adder(log: &Cell<u32>) -> impl Fn(u32) -> u32 + use<> {
    let more = Noted(log, 1).value();
    note(log, 2);
    move |x| x + more
}

/// The same in cells and locks, which the next statement needs again.
#[derive(Default)]
pub struct Lists {
    cell: RefCell<Vec<u32>>,
    lock: Mutex<Vec<u32>>,
    count: Mutex<u32>,
}
impl Lists {
    pub fn fill(&self) -> usize {
        let mut count = self.count.lock().unwrap();
        self.cell.borrow_mut().push(1);
        self.cell.borrow_mut().retain(|x| *x != 5);
        self.lock.lock().unwrap().push(2);
        let last = self.lock.lock().unwrap().pop();
        self.lock.lock().unwrap().extend(last);
        *count += 1;
        self.cell.borrow().len() + self.lock.lock().unwrap().len()
    }
}

/// Refused: what these bind is dropped before their caller goes on.
pub fn bound<'a>(log: &'a Cell<u32>, list: &'a [u32]) -> impl Iterator<Item = u32> + 'a {
    let _held = Noted(log, 1);
    list.iter().map(|x| x + 1)
}
pub fn given<'a>(list: &'a mut [u32], held: Noted<'_>) -> &'a mut u32 {
    &mut list[held.value() as usize]
}
pub fn late(log: &Cell<u32>) -> u32 {
    let mut sum = 0;
    for x in bound(log, &[1, 2]) {
        note(log, x);
        sum += x;
    }
    sum
}
pub fn later(log: &Cell<u32>) -> u32 {
    let mut list = [1, 2];
    let x = given(&mut list, Noted(log, 1));
    note(log, 2);
    *x
}

#[test]
fn locked() {
    let (log, sum) = (Cell::new(0), Mutex::new(0));
    after_a_lock(&log, &sum);
    assert_eq!((log.get(), sum.into_inner().unwrap()), (1234, 4));
}
#[test]
fn written_out() {
    let log = Cell::new(0);
    for x in items(&log, &[4, 5]) {
        note(&log, x);
    }
    assert_eq!(log.replace(0), 1256);
    let mut list = [1, 2];
    let second = place(&log, &mut list);
    note(&log, 3);
    *second = 7;
    assert_eq!((log.replace(0), list), (123, [1, 7]));
    let add = adder(&log);
    note(&log, 3);
    assert_eq!((add(1), log.get()), (2, 123));
}
#[test]
fn filled() {
    let lists = Lists::default();
    assert_eq!((lists.fill(), lists.fill()), (2, 4));
}

fn noted(trace: &Cell<u32>, n: u32) -> u32 {
    trace.set(trace.get() * 10 + n);
    n
}

/// Rust reads both parts of these by position, and so nothing more of the first one.
pub fn zipped(trace: &Cell<u32>, v: &[u32], w: &[u32]) -> u32 {
    let mut sum = 0;
    for (x, y) in v.iter().map(|x| noted(trace, *x)).zip(w) {
        sum += x * y;
    }
    for (x, y) in v.iter().map(|x| 10 / (3 - x)).zip(0..w.len() as u32) {
        sum += x * y;
    }
    sum
}

/// Here it asks the first part once more.
pub fn zipped_after_a_filter(trace: &Cell<u32>, v: &[u32], w: &[u32]) -> u32 {
    let mut sum = 0;
    for (x, y) in v.iter().map(|x| noted(trace, *x)).zip(w.iter().filter(|y| **y > 0)) {
        sum += x * y;
    }
    sum
}

/// `sum` may do either.
pub fn zip_summed(trace: &Cell<u32>, v: &[u32], w: &[u32]) -> u32 {
    v.iter().filter(|x| **x > 0).map(|x| noted(trace, *x)).zip(w).map(|(x, y)| x * y).sum()
}

#[test]
fn zips() {
    let trace = Cell::new(0);
    assert_eq!((zipped(&trace, &[1, 2, 3], &[4, 5]), trace.get()), (24, 12));
    assert_eq!((zipped_after_a_filter(&trace, &[4, 5, 6], &[1, 0, 1]), trace.get()), (9, 12456));
}

/// `eq` compares the lengths first where Rust knows them.
pub fn alike(trace: &Cell<u32>, v: &[u32], w: &[u32]) -> bool {
    v.iter().map(|x| noted(trace, *x)).eq(w.iter().copied())
}

pub fn from_both_ends(v: &[u32]) -> [Option<(usize, u32)>; 3] {
    let mut items = v.iter().copied().enumerate();
    [items.next_back(), items.next(), items.next_back()]
}

/// The first items are still to be skipped.
pub fn skipped_from_the_back(trace: &Cell<u32>, v: &[u32]) -> Option<u32> {
    let mut items = v.iter().map(|x| noted(trace, *x)).skip(1);
    items.next_back()
}

pub fn without_repeats(trace: &Cell<u32>, mut v: Vec<u32>) -> Vec<u32> {
    v.dedup_by_key(|x| noted(trace, *x) / 2);
    v
}

#[test]
fn more_iterators() {
    let trace = Cell::new(0);
    assert_eq!((alike(&trace, &[1, 2], &[1]), trace.get()), (false, 0));
    assert_eq!((alike(&trace, &[1, 2], &[1, 3]), trace.get()), (false, 12));
    assert_eq!(from_both_ends(&[5, 6, 7]), [Some((2, 7)), Some((0, 5)), Some((1, 6))]);
    trace.set(0);
    assert_eq!((without_repeats(&trace, vec![2, 3, 4]), trace.get()), (vec![2, 4], 3242));
}

/// Rust evaluates the skipped items with the first pair, so not at all here.
pub fn skipped_all(trace: &Cell<u32>, v: &[u32], w: &[u32]) -> usize {
    v.iter().map(|x| noted(trace, *x)).skip(3).zip(w).count()
}

pub fn back_from_the_shorter(v: &[u32], w: &[u32]) -> Vec<(u32, u32)> {
    v.iter().copied().zip(w[1..].iter().rev().copied()).rev().collect()
}

#[test]
fn unequal_parts() {
    assert_eq!(back_from_the_shorter(&[1, 2, 3], &[7, 8, 9]), [(2, 8), (1, 9)]);
    assert_eq!(back_from_the_shorter(&[1], &[7, 8, 9]), [(1, 9)]);
    assert_eq!(back_from_the_shorter(&[], &[7, 8]), []);
}

/// `fold` evaluates no item without a partner, but `next` does.
pub fn summed_behind_peekable(trace: &Cell<u32>, v: &[u32], w: &[u32]) -> u32 {
    v.iter().map(|x| noted(trace, *x)).zip(w.iter().take(1)).map(|(x, y)| x + y).peekable().sum()
}

/// `scan` can go on after its end.
pub fn fused(trace: &Cell<u32>, v: &[u32]) -> [Option<u32>; 2] {
    let mut items = v.iter().map(|x| noted(trace, *x)).map_while(|x| (x < 5).then_some(x)).fuse();
    [items.next(), items.next()]
}

/// A `continue` must not go past the check of what `take` has left.
pub fn first_odd(v: &[u32], w: &[u32], count: usize) -> Vec<u32> {
    let mut odd = Vec::new();
    for x in v.iter().chain(w).take(count) {
        if x % 2 == 0 {
            continue;
        }
        odd.push(*x);
    }
    for x in v.iter().flat_map(|x| 0..*x).take(count) {
        if x % 2 == 0 {
            continue;
        }
        odd.push(x + 100);
    }
    odd
}

pub fn none_of_them(trace: &Cell<u32>, v: &[u32]) -> usize {
    v.iter().map(|x| noted(trace, *x)).flat_map(|x| 0..x).take(0).count()
}

/// A `chain` never asks its first part again.
pub fn chained(trace: &Cell<u32>, v: &[u32], w: &[u32]) -> [Option<u32>; 2] {
    let pairs = v.iter().map(|x| noted(trace, *x)).zip(w.iter().filter(|x| **x > 5));
    let mut items = pairs.map(|(x, y)| x + y).chain([7, 8]);
    [items.next(), items.next()]
}

#[test]
fn limits() {
    assert_eq!(first_odd(&[1, 2, 3], &[4, 5], 2), [1]);
    assert_eq!(first_odd(&[1, 2, 3], &[4, 5], 4), [1, 3, 101]);
    assert_eq!(first_odd(&[2, 4], &[6, 5], 1), Vec::<u32>::new());
    let trace = Cell::new(0);
    assert_eq!((none_of_them(&trace, &[2, 3]), trace.get()), (0, 0));
}

/// Both need a helper that can't be written.
pub fn unfinished(a: Option<f64>, b: Option<f64>) -> bool {
    a == b
}
pub fn unfinished_too(a: Option<f64>) -> bool {
    a == Some(1.5)
}

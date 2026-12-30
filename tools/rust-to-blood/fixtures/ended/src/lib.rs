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

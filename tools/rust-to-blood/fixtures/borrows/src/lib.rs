//! A `RefCell` whose borrows could be in conflict, where Rust panics and Blood would go on.
use std::cell::RefCell;

/// Rust keeps the first borrow for the whole `match`.
pub fn matched(c: &RefCell<Vec<i32>>) {
    match c.borrow().len() {
        2 => c.borrow_mut().push(9),
        _ => {}
    }
}

pub fn if_let(c: &RefCell<Vec<i32>>) {
    if let Some(x) = c.borrow().first().copied() {
        c.borrow_mut().push(x);
    }
}

pub fn in_a_closure(c: &RefCell<Vec<i32>>) -> i32 {
    let add = |x: i32| {
        c.borrow_mut().push(x);
        x
    };
    c.borrow()[add(1) as usize]
}

pub fn assigned(c: &RefCell<Vec<i32>>) {
    c.borrow_mut()[0] += c.borrow()[1];
}

/// Here each borrow ends before the next one.
fn one_by_one() -> (Vec<i32>, Vec<i32>, usize) {
    let c = RefCell::new(vec![1, 2]);
    let d = RefCell::new(vec![3]);
    if c.borrow().len() == 2 {
        c.borrow_mut().push(5);
    }
    while c.borrow().len() < 5 {
        let n = c.borrow().len();
        c.borrow_mut().push(n as i32);
    }
    c.borrow_mut().push(d.borrow()[0]);
    c.borrow().iter().for_each(|x| d.borrow_mut().push(*x));
    let both = c.borrow().len() + d.borrow().len();
    (c.into_inner(), d.into_inner(), both)
}

#[test]
fn apart() {
    assert_eq!(one_by_one(), (vec![1, 2, 5, 3, 4, 3], vec![3, 1, 2, 5, 3, 4, 3], 13));
}

#[test]
#[should_panic]
fn in_conflict() {
    matched(&RefCell::new(vec![1, 2]));
}

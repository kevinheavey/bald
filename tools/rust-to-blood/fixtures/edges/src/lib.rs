//! Functions of `std` at the ends of what they take.
use std::collections::VecDeque;

/// From the end, hits that overlap are other ones.
pub fn from_the_end(s: &str) -> Vec<&str> {
    s.rsplit("aa").collect()
}

pub fn bits(a: i32, b: i8) -> [u32; 7] {
    [
        a.leading_zeros(),
        a.trailing_ones(),
        a.count_ones(),
        b.leading_ones(),
        b.trailing_zeros(),
        b.count_zeros(),
        a.checked_ilog2().unwrap_or(99),
    ]
}

pub fn saturated(a: i8, b: i8, c: u16, d: u16) -> (i8, u16) {
    (a.saturating_sub(b), c.saturating_sub(d))
}

pub fn last_bytes() -> (Vec<u8>, Vec<i8>) {
    ((250u8..=255).rev().step_by(2).collect(), (-128i8..-125).collect())
}

pub fn drained(mut v: Vec<i32>) -> (Vec<i32>, Vec<i32>) {
    let part = v.drain(1..3).collect();
    (v, part)
}

/// Refused: Blood has a deque as two lists.
pub fn listed(q: &VecDeque<i32>) -> i32 {
    q.iter().sum()
}

#[test]
fn at_the_ends() {
    assert_eq!(from_the_end("aaa"), ["", "a"]);
    assert_eq!(from_the_end("aabaaaa"), ["", "", "b", ""]);
    assert_eq!(from_the_end(""), [""]);
    assert_eq!(bits(-1, -2), [0, 32, 32, 7, 1, 1, 99]);
    assert_eq!(bits(5, 0), [29, 1, 2, 0, 8, 8, 2]);
    assert_eq!(saturated(-100, 100, 3, 4), (-128, 0));
    assert_eq!(saturated(100, -100, 4, 3), (127, 1));
    assert_eq!(saturated(5, 7, 0, 0), (-2, 0));
    assert_eq!(last_bytes(), (vec![255, 253, 251], vec![-128, -127, -126]));
    assert_eq!(drained(vec![1, 2, 3, 4]), (vec![1, 4], vec![2, 3]));
}

#[test]
fn of_a_deque() {
    assert_eq!(listed(&VecDeque::from([1, 2])), 3);
}

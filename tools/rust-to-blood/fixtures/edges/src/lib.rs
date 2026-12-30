//! Functions of `std` at the ends of what they take.
use std::collections::VecDeque;
use std::time::Duration;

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

/// What `Debug` says of errors of `std`, and of texts with a width, which pads none in quotes.
pub fn errors(n: i64, wide: i128, s: &str, bytes: &[u8]) -> [String; 4] {
    [
        format!("{:?} {:?}", u8::try_from(n), i64::try_from(wide)),
        format!("{:?} {:#?}", s.parse::<i32>(), s.parse::<u8>()),
        format!("{:#?}", std::str::from_utf8(bytes)),
        format!("[{s:5?}] [{:4?}] [{:6?}]", 'c', n < 0),
    ]
}

#[test]
fn shown_errors() {
    let [a, b, c, d] = errors(-1, 1 << 90, "", &[65, 255]);
    assert_eq!(a, "Err(TryFromIntError(NegOverflow)) Err(TryFromIntError(PosOverflow))");
    assert_eq!(b, "Err(ParseIntError { kind: Empty }) Err(\n    ParseIntError {\n        kind: Empty,\n    },\n)");
    assert_eq!(
        c,
        "Err(\n    Utf8Error {\n        valid_up_to: 1,\n        error_len: Some(\n            1,\n        ),\n    },\n)"
    );
    assert_eq!(d, "[\"\"] ['c'] [true  ]");
    let [a, _, c, d] = errors(300, i128::MIN, "x", &[0xe0]);
    assert_eq!(a, "Err(TryFromIntError(PosOverflow)) Err(TryFromIntError(NegOverflow))");
    assert!(c.contains("error_len: None"));
    assert_eq!(d, "[\"x\"] ['c'] [false ]");
}

/// Blood has the same type for these numbers and durations.
pub fn alike(n: &[u64], d: &[Duration]) -> String {
    format!("{n:?} {d:?} {:?} {:?}", vec![n.to_vec()], vec![d.to_vec()])
}

#[test]
fn shown_apart() {
    assert_eq!(alike(&[5], &[Duration::from_nanos(5)]), "[5] [5ns] [[5]] [[5ns]]");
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

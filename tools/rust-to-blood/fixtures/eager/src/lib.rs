//! What Rust evaluates even if nothing uses it, and in which order.
use std::cell::Cell;

/// Notes when it is dropped.
pub struct Noted<'a>(i32, &'a Cell<i32>);
impl Drop for Noted<'_> {
    fn drop(&mut self) {
        self.1.set(self.1.get() * 10 + self.0);
    }
}

fn small(n: i32) -> Option<i32> {
    (n < 5).then_some(n)
}

/// The defaults come after the `pop`.
pub fn defaults(mut v: Vec<i32>) -> (i32, i32, i32) {
    let a = v.pop().unwrap_or(v.len() as i32);
    let b = v.pop().map_or(v.len() as i32, |x| x + v.len() as i32);
    (a, b, v.pop().unwrap_or(v.len() as i32 - 7))
}

pub fn missing_default(v: &[i32], n: Option<i32>) -> i32 {
    n.unwrap_or(v[9])
}
pub fn missing_statement(v: &[i32]) {
    v[9];
}
pub fn missing_dropped(v: &[i32]) {
    drop(v[9]);
}
pub fn missing_argument(v: &[i32]) -> i32 {
    let first = |a: i32, _b: i32| a;
    first(1, v[9])
}
pub fn missing_in_none(v: &[i32]) -> [i32; 0] {
    [v[9]; 0]
}

/// Both arguments are evaluated in order.
pub fn arguments(v: &mut Vec<i32>) -> i32 {
    let mut add = |n: i32| {
        v.push(n);
        n
    };
    let both = |a: i32, b: i32| a * 10 + b;
    both(add(1), if add(2) == 2 { [7, 8][1] } else { 0 })
}

/// A cast that loses something, beside other arms.
pub fn narrowed(n: Option<i32>) -> i32 {
    match n {
        Some(n) if n as u8 == 1 => 1,
        Some(n) if n as i8 as i32 == n => 2,
        Some(_) => 3,
        None => 4,
    }
}
pub fn popped(v: &mut Vec<i32>, n: Option<i32>) -> i32 {
    match n {
        Some(n) if v.pop() == Some(n) => 1,
        Some(_) if v.pop().is_some() => 2,
        _ => v.len() as i32,
    }
}

/// Each side is evaluated once, and what it makes is dropped at once.
pub fn sides(seen: &Cell<i32>) -> i32 {
    let mut found = 0;
    if Noted(1, seen).0 == 1 && Noted(2, seen).0 == 2 {
        found += seen.get();
    }
    if Noted(3, seen).0 == 1 || Noted(4, seen).0 == 4 {
        found += seen.get();
    }
    found
}

/// Without an `else` it is dropped after the body.
pub fn to_the_end(seen: &Cell<i32>) {
    if let Some(n) = small(Noted(1, seen).0) {
        seen.set(seen.get() * 10 + n + 1);
    }
}

/// Refused: the temporary would have to be dropped before the `else`.
pub fn before_else(seen: &Cell<i32>) {
    if let Some(n) = small(Noted(9, seen).0) {
        seen.set(n);
    } else {
        seen.set(seen.get() * 10 + 2);
    }
}

pub fn or_return(seen: &Cell<i32>) -> i32 {
    let Some(n) = small(Noted(9, seen).0) else {
        return seen.get();
    };
    n
}

/// The source of an iterator is found before the first item is asked for.
pub fn chained(v: &[i32], w: &[i32], from: usize) -> Option<i32> {
    v.iter().chain(w[from..].iter()).copied().find(|n| *n == 2)
}
pub fn chained_range(v: &[i32], at: usize) -> bool {
    v.iter().copied().chain(0..v[at]).any(|n| n == 2)
}
pub fn kept(v: &[i32], from: usize) -> i32 {
    let _pairs = v[from..].chunks(2);
    1
}
pub fn unused(v: &[i32], from: usize) -> i32 {
    let _ = v[from..].iter();
    1
}

/// Nothing more is asked for after the first `None`.
pub fn reduced(v: &[i32]) -> Option<i32> {
    v.iter().copied().map_while(small).reduce(|a, b| a - b)
}

/// Refused: the first part would go on after its end.
pub fn restarted(v: &[i32]) -> [Option<i32>; 4] {
    let mut all = v.iter().copied().map_while(small).chain(20..22);
    [all.next(), all.next(), all.next(), all.next()]
}

/// Bytes as numbers, kept as an iterator.
pub fn numbers(s: &str) -> Option<i32> {
    s.bytes().map(|b| b as i32).reduce(|a, b| a * 2 - b)
}

fn noted(seen: &Cell<i32>, n: i32) -> i32 {
    seen.set(seen.get() * 10 + n);
    n
}

/// A count is asked for once.
pub fn counted(seen: &Cell<i32>) -> Vec<i32> {
    std::iter::repeat_n(noted(seen, 7), noted(seen, 2) as usize).collect()
}
/// The pieces, the char and the new text, in this order.
pub fn searched<'a>(seen: &Cell<i32>, s: &'a str, by: &[&str]) -> (Vec<&'a str>, String) {
    let sign = |n: i32| if noted(seen, n) > 3 { '-' } else { '+' };
    let parts = s.splitn(noted(seen, 2) as usize, sign(3)).collect();
    (parts, s.replace(sign(4), by[noted(seen, 1) as usize]))
}
/// An empty text is before every char, and at the end.
pub fn by_nothing<'a>(s: &'a str, by: &str) -> (String, Vec<&'a str>, Vec<&'a str>, usize) {
    (s.replace(by, "."), s.split(by).collect(), s.splitn(3, by).collect(), s.rsplit(by).count())
}
/// Refused: Blood compares other pairs.
pub fn compared(v: &mut [i32]) -> i32 {
    let mut n = 0;
    v.sort_by_key(|x| {
        n += 1;
        *x
    });
    n
}

#[test]
fn searches() {
    let seen = Cell::new(0);
    assert_eq!(counted(&seen), [7, 7]);
    assert_eq!(seen.get(), 72);
    let seen = Cell::new(0);
    assert_eq!(searched(&seen, "a+b-c+d", &["", "="]), (vec!["a", "b-c+d"], "a+b=c+d".to_string()));
    assert_eq!(seen.get(), 2341);
    let (new, parts, some, count) = by_nothing("aéb", "");
    assert_eq!((new.as_str(), count), (".a.é.b.", 5));
    assert_eq!(parts, ["", "a", "é", "b", ""]);
    assert_eq!(some, ["", "a", "éb"]);
    assert_eq!(by_nothing("", "").0, ".");
    assert_eq!(by_nothing("aa", "a").0, "..");
}

#[test]
fn in_order() {
    assert_eq!(defaults(vec![1, 2, 3]), (3, 3, 1));
    assert_eq!(defaults(vec![]), (0, 0, -7));
    let mut v = vec![];
    assert_eq!(arguments(&mut v), 18);
    assert_eq!(v, [1, 2]);
}

#[test]
fn guards() {
    assert_eq!([257, 5, 200].map(|n| narrowed(Some(n))), [1, 2, 3]);
    assert_eq!(narrowed(None), 4);
    let mut v = vec![1, 2, 3];
    assert_eq!(popped(&mut v, Some(3)), 1);
    assert_eq!(popped(&mut v, Some(3)), 2);
    assert_eq!(popped(&mut v, Some(3)), 0);
}

#[test]
fn temporaries() {
    let seen = Cell::new(0);
    assert_eq!(sides(&seen), 12 + 1234);
    let seen = Cell::new(0);
    to_the_end(&seen);
    assert_eq!(seen.get(), 21);
}

#[test]
fn sources() {
    assert_eq!(chained(&[1, 3], &[4, 2], 1), Some(2));
    assert!(chained_range(&[1, 3], 1));
    assert_eq!((kept(&[1], 1), unused(&[1], 0)), (1, 1));
    assert_eq!(reduced(&[4, 1, 9, 2]), Some(3));
    assert_eq!(reduced(&[9, 4, 1]), None);
    assert_eq!(numbers("abc"), Some((97 * 2 - 98) * 2 - 99));
}

/// A place that is only looked at.
pub fn missing_borrowed(v: &[i32], at: usize) {
    drop(&v[at]);
}
pub fn missing_size(v: &[i32], at: usize) -> usize {
    std::mem::size_of_val(&v[at])
}
pub fn missing_beside(v: &[i32], from: usize) -> i32 {
    let (_, one) = (v[from..].iter(), 1);
    one
}

/// `&mut` to an item that nobody uses.
pub fn missing_lent(v: &mut [i32], at: usize) -> i32 {
    let _lent = &mut v[at];
    1
}
fn item(v: &mut [i32], at: usize) -> &mut i32 {
    &mut v[at]
}
fn some_item(v: &mut [i32], at: usize) -> Option<&mut i32> {
    if at > 5 { None } else { Some(&mut v[at]) }
}
pub fn missing_from(v: &mut [i32], at: usize) -> i32 {
    let lent = item(v, at);
    if at == 1 {
        return 1;
    }
    *lent
}
pub fn missing_in_some(v: &mut [i32], at: usize) -> bool {
    some_item(v, at).is_some()
}

#[test]
fn lent_items() {
    let mut v = [1, 2];
    assert_eq!((missing_lent(&mut v, 1), missing_from(&mut v, 0)), (1, 1));
    assert_eq!((missing_in_some(&mut v, 1), missing_in_some(&mut v, 9)), (true, false));
}
#[test]
#[should_panic(expected = "index out of bounds: the len is 1 but the index is 1")]
fn no_lent() {
    missing_lent(&mut [1], 1);
}
#[test]
#[should_panic(expected = "index out of bounds: the len is 1 but the index is 1")]
fn no_lent_from() {
    missing_from(&mut [1], 1);
}
#[test]
#[should_panic]
fn no_lent_in_some() {
    missing_in_some(&mut [1], 1);
}
#[test]
#[should_panic]
fn no_borrowed() {
    missing_borrowed(&[1], 1);
}
#[test]
#[should_panic]
fn no_size() {
    missing_size(&[1], 1);
}
#[test]
#[should_panic]
fn no_beside() {
    missing_beside(&[1], 2);
}
#[test]
#[should_panic]
fn no_default() {
    missing_default(&[1], Some(1));
}
#[test]
#[should_panic]
fn no_statement() {
    missing_statement(&[1]);
}
#[test]
#[should_panic]
fn no_dropped() {
    missing_dropped(&[1]);
}
#[test]
#[should_panic]
fn no_argument() {
    missing_argument(&[1]);
}
#[test]
#[should_panic]
fn no_repeated() {
    missing_in_none(&[1]);
}
#[test]
#[should_panic]
fn no_second_part() {
    chained(&[2], &[1], 9);
}
#[test]
#[should_panic]
fn no_range() {
    chained_range(&[2], 9);
}
#[test]
#[should_panic]
fn no_kept() {
    kept(&[2], 9);
}
#[test]
#[should_panic]
fn no_unused() {
    unused(&[2], 9);
}

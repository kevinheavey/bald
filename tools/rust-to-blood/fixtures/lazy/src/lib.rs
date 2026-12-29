//! `LazyCell` in a variable.
use std::cell::{Cell, LazyCell};

fn asked(items: &[u32], limit: u32, runs: &Cell<u32>) -> usize {
    let sum = LazyCell::new(|| {
        runs.set(runs.get() + 1);
        items.iter().sum::<u32>()
    });
    let mut count = 0;
    for &item in items {
        if item > limit && *sum > 10 {
            count += 1;
        }
    }
    count
}

fn words(text: &str, n: usize) -> (usize, Option<usize>) {
    let words = LazyCell::new(|| text.split(' ').collect::<Vec<_>>());
    if n == 0 {
        return (0, None);
    }
    let last = LazyCell::new(|| words.last().map(|w| w.len()));
    let found = last.filter(|&w| w == n);
    (words.len(), found)
}

fn owned(text: &str) -> usize {
    let upper = LazyCell::new(|| text.to_ascii_uppercase());
    let mut n = 0;
    for part in text.split(',') {
        if part.len() > 1 && upper.contains("AB") {
            n += upper.len();
        }
    }
    (0..n).filter(|n| upper.len() > *n).count() + n
}

#[test]
fn made_once_or_never() {
    let runs = Cell::new(0);
    assert_eq!((asked(&[1, 2], 5, &runs), runs.get()), (0, 0));
    assert_eq!((asked(&[1, 7, 8], 5, &runs), runs.get()), (2, 1));
    assert_eq!((asked(&[1, 7], 5, &runs), runs.get()), (0, 2));
    assert_eq!([words("a bc", 0), words("a bc", 2), words("a bc", 3)], [(0, None), (2, Some(2)), (2, None)]);
    assert_eq!([owned("ab,cd,e"), owned("a"), owned("xy,z")], [21, 0, 0]);
}

struct Found {
    names: Vec<String>,
    last: Option<u8>,
}

#[test]
fn a_struct() {
    let found = LazyCell::new(|| Found { names: vec!["a".into(), "bc".into()], last: Some(3) });
    let sizes: Vec<_> = (0..3).map(|i| found.names.get(i).map_or(9, String::len)).collect();
    assert_eq!((sizes, found.last), (vec![1, 2, 9], Some(3)));
    assert_eq!(found.names.iter().map(String::as_str).collect::<Vec<_>>().concat(), "abc");
}

#[test]
fn a_constant_many_times() {
    const PART: &[u8] = &[1, 2];
    let parts = vec![PART; 3];
    assert_eq!((parts.len(), parts.concat()), (3, vec![1, 2, 1, 2, 1, 2]));
}

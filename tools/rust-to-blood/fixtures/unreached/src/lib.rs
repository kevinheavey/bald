//! Forms that Blood takes only when they are written in one way.
use std::collections::BTreeMap;

pub type Rows = [(&'static str, &'static [&'static str]); 3];
const ROWS: Rows = [("a", &["b", "c"]), ("b", &[]), ("c", &["a"])];

fn implied(name: &str) -> &'static [&'static str] {
    for (row, more) in ROWS {
        if row == name {
            return more;
        }
    }
    &[]
}

#[test]
fn a_table_with_lists_in_it() {
    assert_eq!(implied("a"), ["b", "c"]);
    assert_eq!(implied("b").len(), 0);
    assert_eq!(implied("d").len(), 0);
    let all: usize = ROWS.iter().map(|(name, more)| name.len() + more.len()).sum();
    assert_eq!(all, 6);
}

/// Two sources, one of which is checked in each turn.
fn differing<'a>(first: &'a [&'a str], second: &[Vec<u8>]) -> Result<Vec<String>, std::str::Utf8Error> {
    let mut seen: Vec<&str> = Vec::new();
    let mut twice = Vec::new();
    for text in first {
        if !seen.contains(text) {
            seen.push(text);
        }
    }
    for bytes in second {
        let text = std::str::from_utf8(bytes)?;
        if seen.contains(&text) {
            twice.push(format!("{text}/{}", seen.len()));
        } else {
            seen.push(text);
        }
    }
    Ok(twice)
}

#[test]
fn a_list_of_checked_texts() {
    let second = [b"x".to_vec(), b"b".to_vec(), b"x".to_vec()];
    assert_eq!(differing(&["a", "b", "a"], &second).unwrap(), ["b/3", "x/3"]);
    assert!(differing(&[], &[vec![0xff]]).is_err());
}

/// A name that Blood has as well.
#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Ordering {
    First,
    Last,
}

fn turned(x: Ordering) -> Ordering {
    match x {
        Ordering::First => Ordering::Last,
        Ordering::Last => Ordering::First,
    }
}

#[test]
fn a_type_with_a_name_of_the_standard_library() {
    assert_eq!(turned(Ordering::First), Ordering::Last);
    assert_eq!(turned(Ordering::Last), Ordering::First);
    assert_eq!(3.cmp(&2), std::cmp::Ordering::Greater);
}

type Slot<'a> = Option<(&'a str, (u64, u64))>;

fn moved(slots: &mut [Slot<'_>], at: usize, to: u64) {
    if let Some((_, (from, _))) = &mut slots[at] {
        *from = to;
    }
}

#[test]
fn a_number_beside_a_view_in_an_item() {
    let mut slots = vec![Some(("a", (1, 2))), None, Some(("b", (3, 4)))];
    moved(&mut slots, 0, 9);
    moved(&mut slots, 1, 9);
    assert_eq!(slots, [Some(("a", (9, 2))), None, Some(("b", (3, 4)))]);
}

/// The names that a list of rows gives to others.
fn renames<'a>(rows: &'a [[String; 3]]) -> BTreeMap<&'a str, (&'a str, usize)> {
    let mut names = BTreeMap::new();
    for (i, [from, to, note]) in rows.iter().enumerate() {
        names.insert(from.as_str(), (to.as_str(), i + note.len()));
    }
    names
}

#[test]
fn texts_of_arrays_in_a_list() {
    let row = |a: &str, b: &str, c: &str| [a.to_string(), b.to_string(), c.to_string()];
    let rows = vec![row("a", "b", "--"), row("c", "d", ""), row("a", "e", "-")];
    let names = renames(&rows);
    assert_eq!(names["a"], ("e", 3));
    assert_eq!(names["c"], ("d", 1));
    assert_eq!(names.len(), 2);
}

struct Table<'a> {
    starts: Vec<usize>,
    names: Vec<Option<&'a str>>,
}

impl<'a> Table<'a> {
    fn row(&self, i: usize) -> Option<&[Option<&'a str>]> {
        (i + 1 < self.starts.len()).then(|| &self.names[self.starts[i]..self.starts[i + 1]])
    }
}

enum Names<'a> {
    Few(Vec<&'a str>),
    Many(Table<'a>),
}

impl<'a> Names<'a> {
    fn get(&self, kind: usize, at: usize) -> Option<&'a str> {
        match self {
            Names::Few(names) => names.get(at).copied(),
            Names::Many(table) => {
                let row = table.row(kind)?;
                row.get(at).copied()?
            }
        }
    }
}

#[test]
fn a_part_of_what_an_arm_finds() {
    let many = Names::Many(Table { starts: vec![0, 1, 3], names: vec![Some("a"), None, Some("c")] });
    assert_eq!((many.get(0, 0), many.get(1, 0), many.get(1, 1)), (Some("a"), None, Some("c")));
    assert_eq!((many.get(0, 1), many.get(2, 0)), (None, None));
    let few = Names::Few(vec!["x"]);
    assert_eq!((few.get(5, 0), few.get(0, 1)), (Some("x"), None));
}

struct Losers {
    #[allow(clippy::box_collection)]
    rows: Option<Box<Vec<usize>>>,
}

impl Losers {
    fn has(&self, x: usize) -> bool {
        self.rows.as_ref().is_some_and(|rows| rows.binary_search(&x).is_ok())
    }
}

#[test]
fn a_list_in_a_box() {
    let some = Losers { rows: Some(Box::new(vec![1, 4, 9])) };
    assert!(some.has(4) && !some.has(5));
    assert!(!Losers { rows: None }.has(4));
}

fn sizes(x: u32) -> (u32, Option<u32>, Vec<i32>) {
    (x.ilog2(), x.checked_ilog2(), (-1..=2).rev().collect())
}

#[test]
fn logarithms_and_ranges() {
    assert_eq!(sizes(1), (0, Some(0), vec![2, 1, 0, -1]));
    assert_eq!(sizes(1025).0, 10);
    assert_eq!((0u32.checked_ilog2(), u32::MAX.ilog2(), 256u64.ilog2()), (None, 31, 8));
}

/// A part of a header, which holds a copy of its bytes in Blood.
#[derive(Clone, Copy)]
struct Header<'a> {
    bytes: &'a [u8; 2],
}

fn named<'a>(names: &'a [u8], header: Header<'a>) -> Option<&'a [u8]> {
    let rest = names.get(usize::from(header.bytes[0])..)?;
    rest.get(..usize::from(header.bytes[1]))
}

fn all_named<'a>(names: &'a [u8], headers: &'a [[u8; 2]]) -> Vec<Option<&'a [u8]>> {
    let mut all: Vec<Option<&[u8]>> = Vec::new();
    for (i, header) in headers.iter().map(|bytes| Header { bytes }).enumerate() {
        if let Some(name) = named(names, header) {
            all.resize(headers.len(), None);
            all[i] = Some(name);
        }
    }
    all
}

#[test]
fn a_header_made_in_each_turn() {
    let all = all_named(b"abcd", &[[0, 2], [9, 1], [3, 1]]);
    assert_eq!(all, [Some(&b"ab"[..]), None, Some(&b"d"[..])]);
    assert!(all_named(b"", &[[1, 0]]).is_empty());
}

fn blob(bytes: &[u8]) -> &[u8] {
    let mut found = &[][..];
    if let Some(rest) = bytes.strip_prefix(b"x") {
        found = rest;
    }
    found
}

#[test]
fn a_slice_of_nothing() {
    assert_eq!(blob(b"xyz"), b"yz");
    assert_eq!(blob(b"yz"), b"");
}

fn identity(x: u128) -> (std::num::NonZeroU128, bool) {
    let x = std::num::NonZeroU128::new(x);
    (x.unwrap_or(std::num::NonZeroU128::MIN), x.is_some())
}

#[test]
fn wide_numbers_that_are_not_zero() {
    let wide = identity(1 << 100);
    assert_eq!((wide.0.get(), wide.1), (1 << 100, true));
    assert_eq!((identity(0).0.get(), identity(0).1), (1, false));
}

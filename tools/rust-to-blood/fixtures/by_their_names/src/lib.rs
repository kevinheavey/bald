//! Lists of arrays as one list, and `Option::as_ref` by its name.
use std::collections::HashMap;

pub fn rows(n: u32) -> Box<[u8]> {
    let mut rows = Vec::<[u8; 3]>::new();
    for i in 0..n {
        rows.push([i as u8, 7, (i >> 8) as u8]);
    }
    rows.into_flattened().into_boxed_slice()
}

pub fn sums(rows: Vec<[u64; 2]>) -> u64 {
    rows.into_flattened().iter().sum()
}

pub enum Entry {
    Body { at: u64, name: String },
    Empty,
}

pub fn entry<'a>(all: &'a HashMap<String, HashMap<String, Option<Entry>>>, one: &str, name: &str) -> Option<&'a Entry> {
    all.get(one).and_then(|d| d.get(name)).and_then(Option::as_ref)
}

pub fn number(all: &[Option<u32>], i: usize) -> Option<&u32> {
    all.get(i).and_then(Option::as_ref)
}

#[test]
fn flat() {
    assert_eq!(*rows(3), [0, 7, 0, 1, 7, 0, 2, 7, 0]);
    assert!(rows(0).is_empty());
    assert_eq!(sums(vec![[1, 2], [3, 4]]), 10);
}

#[test]
fn as_ref_by_its_name() {
    let mut directory = HashMap::new();
    directory.insert("x".to_owned(), Some(Entry::Body { at: 4, name: "n".to_owned() }));
    directory.insert("y".to_owned(), None);
    directory.insert("z".to_owned(), Some(Entry::Empty));
    let all = HashMap::from([("a".to_owned(), directory)]);
    let shown = |name: &str| match entry(&all, "a", name) {
        Some(Entry::Body { at, name }) => format!("{at}{name}"),
        Some(Entry::Empty) => "empty".to_owned(),
        None => "none".to_owned(),
    };
    assert_eq!([shown("x"), shown("y"), shown("z"), shown("w")], ["4n", "none", "empty", "none"]);
    assert_eq!((number(&[Some(4), None], 0), number(&[Some(4), None], 1), number(&[], 0)), (Some(&4), None, None));
}

pub struct Facts {
    counts: Option<Counts>,
    sizes: Vec<u32>,
}

pub struct Counts {
    of: Vec<u64>,
    first: u32,
}

pub struct Inputs<'a> {
    facts: &'a Facts,
    more: bool,
}

impl Inputs<'_> {
    pub fn header(&self) -> Option<(usize, Option<u32>)> {
        let facts = self.facts;
        let counts = facts.counts.as_ref();
        let (size, first) = match (self.more, counts) {
            (false, _) => (0, None),
            (true, None) => (facts.sizes.len(), None),
            (true, Some(counts)) => (facts.sizes.len() + counts.of.len(), Some(counts.first)),
        };
        (size < 5).then_some((size, first))
    }
}

#[test]
fn through_a_local_view() {
    let mut facts = Facts { counts: None, sizes: vec![1, 2] };
    assert_eq!(Inputs { facts: &facts, more: false }.header(), Some((0, None)));
    assert_eq!(Inputs { facts: &facts, more: true }.header(), Some((2, None)));
    facts.counts = Some(Counts { of: vec![7], first: 9 });
    assert_eq!(Inputs { facts: &facts, more: true }.header(), Some((3, Some(9))));
}

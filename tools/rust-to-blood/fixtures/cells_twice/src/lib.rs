//! Cells reached in two ways, few places in a loop, and which variant a value has.
use std::collections::{HashMap, HashSet};
use std::sync::OnceLock;

#[derive(Default)]
pub struct Parts {
    names: OnceLock<Vec<String>>,
    others: OnceLock<Vec<String>>,
    base: usize,
}
pub struct State<'a> {
    names: &'a Vec<String>,
}
impl Parts {
    fn state(&self) -> State<'_> {
        State { names: self.names.get_or_init(Vec::new) }
    }
}
/// One cell under two names, and another one beside it.
pub fn looks(parts: &Parts, name: &str) -> (usize, bool, usize) {
    let names = parts.state().names;
    let known = parts.names.get_or_init(Vec::new).iter().any(|n| n == name);
    let others = parts.others.get_or_init(|| vec![name.to_owned(); parts.base]);
    let mut sum = 0;
    for other in others {
        sum += names.iter().filter(|n| *n == other).count();
    }
    (names.len(), known, sum)
}
#[test]
fn one_cell_twice() {
    let parts = Parts { base: 3, ..Parts::default() };
    let empty = Parts { base: 3, ..Parts::default() };
    assert_eq!(looks(&empty, "a"), (0, false, 0));
    parts.names.set(vec!["a".into(), "b".into(), "a".into()]).unwrap();
    assert_eq!(looks(&parts, "a"), (3, true, 6));
    assert_eq!(looks(&parts, "c"), (3, false, 6));
}

pub struct Rows {
    first: Vec<u32>,
    second: Vec<u32>,
    more: Vec<Vec<u32>>,
}
impl Rows {
    /// Takes the largest number off every list that ends with it.
    fn next(&mut self) -> Option<u32> {
        let lists = || [&self.first, &self.second].into_iter().chain(&self.more);
        let next = lists().filter_map(|list| list.last().copied()).max()?;
        for list in [&mut self.first, &mut self.second].into_iter().chain(&mut self.more) {
            if list.last() == Some(&next) {
                list.pop();
            }
        }
        Some(next)
    }
}
pub fn raised(a: &mut u32, by: u32) -> u32 {
    let mut b = 7;
    for x in [&mut *a, &mut b] {
        *x += by;
    }
    b
}
#[test]
fn few_places() {
    let mut rows = Rows { first: vec![1, 4, 4], second: vec![2, 4], more: vec![vec![1, 2, 9], vec![], vec![4]] };
    let mut all = Vec::new();
    while let Some(next) = rows.next() {
        all.push(next);
    }
    assert_eq!(all, [9, 4, 4, 2, 1]);
    let mut a = 1;
    let b = raised(&mut a, 5);
    assert_eq!((b, a), (12, 6));
}

pub enum Shape {
    Dot,
    Line(u32),
    Box { w: u32, h: u32 },
    Name(String),
}
pub fn kinds(shapes: &[Shape]) -> (usize, usize) {
    let mut seen = HashMap::new();
    let mut only = HashSet::new();
    for (i, shape) in shapes.iter().enumerate() {
        let kind = std::mem::discriminant(shape);
        *seen.entry((kind, i % 2 == 0)).or_insert(0usize) += 1;
        only.insert(kind);
    }
    (seen.len(), only.len())
}
#[test]
fn variants() {
    let shapes =
        [Shape::Dot, Shape::Line(1), Shape::Line(2), Shape::Box { w: 1, h: 2 }, Shape::Name("a".into()), Shape::Dot];
    assert_eq!(kinds(&shapes), (6, 4));
    assert!(std::mem::discriminant(&shapes[1]) == std::mem::discriminant(&shapes[2]));
    assert!(std::mem::discriminant(&shapes[0]) != std::mem::discriminant(&shapes[3]));
}

#[derive(Clone, Copy)]
pub struct Section {
    kind: u32,
    at: usize,
    size: usize,
    flags: [u64; 3],
}
impl Section {
    fn bytes(self, data: &[u8]) -> Option<&[u8]> {
        if self.kind == 8 { Some(&[]) } else { data.get(self.at..self.at + self.size) }
    }
}
pub struct Image<'a> {
    data: &'a [u8],
    sections: Vec<Section>,
}
impl<'a> Image<'a> {
    /// The struct is copied out of the list at the `?`.
    fn bytes(&self, index: usize) -> Option<&'a [u8]> {
        self.sections.get(index)?.bytes(self.data)
    }
}
/// The length and the first byte.
pub fn start(image: &Image, index: usize) -> Option<(usize, u8)> {
    let bytes = image.bytes(index)?;
    Some((bytes.len(), bytes.first().copied().unwrap_or(9)))
}
#[test]
fn copied_from_a_list() {
    let made = |kind, at, size| Section { kind, at, size, flags: [at as u64; 3] };
    let data = vec![1, 2, 3, 4];
    let image = Image { data: &data, sections: vec![made(1, 1, 2), made(8, 9, 9), made(1, 3, 2)] };
    assert_eq!(image.sections[0].flags, [1; 3]);
    assert_eq!((start(&image, 0), start(&image, 1)), (Some((2, 2)), Some((0, 9))));
    assert_eq!((start(&image, 2), start(&image, 3)), (None, None));
}

#[derive(Default)]
pub struct Recovery {
    path: String,
    kept: Vec<u8>,
}
#[derive(Default)]
pub struct Configuration {
    path: String,
    recovery: Option<Box<Recovery>>,
    recovering: std::sync::atomic::AtomicBool,
}
impl Configuration {
    fn active(&self) -> Option<&Recovery> {
        self.recovery.as_deref().filter(|_| self.recovering.load(std::sync::atomic::Ordering::Acquire))
    }
    pub fn path(&self) -> &str {
        self.active().map_or(&self.path, |r| &r.path)
    }
    pub fn kept(&self) -> usize {
        self.recovery.as_deref().map_or(9, |r| r.kept.len())
    }
}
#[test]
fn boxed_or_not() {
    let mut of = Configuration { path: "a".into(), ..Configuration::default() };
    assert_eq!((of.path(), of.kept()), ("a", 9));
    of.recovery = Some(Box::new(Recovery { path: "b".into(), kept: vec![1, 2] }));
    assert_eq!((of.path(), of.kept()), ("a", 2));
    of.recovering.store(true, std::sync::atomic::Ordering::Release);
    assert_eq!(of.path(), "b");
}

/// Two cells of a list that may be the same one.
pub struct Files {
    names: Vec<OnceLock<Vec<String>>>,
    made: std::cell::Cell<usize>,
}
impl Files {
    fn names(&self, file: usize) -> &Vec<String> {
        self.names[file].get_or_init(|| {
            self.made.set(self.made.get() + 1);
            (0..file + 1).map(|i| format!("{file}{i}")).collect()
        })
    }
    fn shared(&self, a: usize, b: usize) -> usize {
        let (first, second) = (self.names(a), self.names(b));
        first.iter().filter(|n| second.contains(n)).count() * 10 + second.len()
    }
    fn known(&self, a: usize, b: usize) -> (Option<usize>, Option<usize>) {
        let (first, second) = (self.names[a].get(), self.names[b].get());
        (first.map(|n| n.len()), second.map(|n| n.len()))
    }
    fn every(&self, a: usize) -> usize {
        let first = self.names(a);
        let mut sum = 0;
        for b in 0..self.names.len() {
            let second = self.names(b);
            sum = sum * 10 + second.len() + first.len();
        }
        sum
    }
}
#[test]
fn two_of_a_list() {
    let files = Files { names: (0..3).map(|_| OnceLock::new()).collect(), made: std::cell::Cell::new(0) };
    assert_eq!(files.known(1, 1), (None, None));
    assert_eq!(files.shared(1, 1), 22);
    assert_eq!(files.known(1, 1), (Some(2), Some(2)));
    // An empty one beside a full one.
    assert_eq!(files.known(1, 2), (Some(2), None));
    assert_eq!(files.known(2, 1), (None, Some(2)));
    assert_eq!(files.shared(2, 1), 2);
    assert_eq!(files.shared(1, 0), 1);
    assert_eq!(files.every(1), 345);
    assert_eq!(files.every(2), 456);
    assert_eq!(files.made.get(), 3);
}

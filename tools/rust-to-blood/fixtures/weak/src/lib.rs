//! A `Weak` that is kept, but that nothing here makes or looks through.
use std::sync::{Arc, Weak};

pub struct Report {
    lines: Vec<String>,
}

#[derive(Clone, Debug)]
pub struct Writer(Weak<Report>);

#[derive(Clone, Debug, Default)]
pub struct Options {
    writer: Option<Writer>,
    names: Vec<String>,
    level: u32,
}

impl Options {
    fn quiet(&self) -> bool {
        self.writer.is_none() && self.level == 0
    }

    fn raised(mut self, by: u32) -> Self {
        self.level += by;
        self.writer = None;
        self
    }
}

pub fn made(report: &Arc<Report>) -> Writer {
    Writer(Arc::downgrade(report))
}

pub fn looked_at(writer: &Writer) -> usize {
    writer.0.upgrade().map_or(0, |report| report.lines.len())
}

pub fn empty() -> Writer {
    Writer(Weak::new())
}

pub fn counted(writer: &Writer) -> usize {
    writer.0.strong_count()
}

pub fn same(a: &Writer, b: &Writer) -> bool {
    a.0.ptr_eq(&b.0)
}

/// Any copy keeps the last owner from changing it in place.
pub fn changed(mut report: Arc<Report>) -> bool {
    Arc::get_mut(&mut report).is_some()
}

pub fn copied(writer: &Writer) -> (Writer, Writer) {
    (writer.clone(), writer.clone())
}

#[test]
fn options() {
    let options = Options { names: vec!["a".into()], ..Options::default() };
    assert!(options.quiet());
    let other = options.clone().raised(2);
    assert!(!other.quiet());
    assert_eq!(other.names, options.names);
    assert_eq!(format!("{other:?}"), "Options { writer: None, names: [\"a\"], level: 2 }");
}

/// What is never dropped, of something that does nothing when it is.
pub struct Lasting<T> {
    value: std::mem::ManuallyDrop<T>,
}

impl<T> Lasting<T> {
    pub const fn new(value: T) -> Self {
        Self { value: std::mem::ManuallyDrop::new(value) }
    }

    pub fn value(&self) -> &T {
        &self.value
    }

    pub fn back(self) -> T {
        std::mem::ManuallyDrop::into_inner(self.value)
    }
}

#[test]
fn lasting() {
    let list = Lasting::new(vec![1, 2, 3]);
    assert_eq!(list.value().iter().sum::<i32>(), 6);
    assert_eq!(list.back(), [1, 2, 3]);
    let name = Lasting::new((String::from("name"), 7u8));
    assert_eq!(name.value().0, "name");
    assert_eq!(name.back().1, 7);
}

struct Told<'a>(&'a std::cell::Cell<u32>);

impl Drop for Told<'_> {
    fn drop(&mut self) {
        self.0.set(self.0.get() + 1);
    }
}

pub fn not_told(count: &std::cell::Cell<u32>) {
    let _kept = Lasting::new(Told(count));
}

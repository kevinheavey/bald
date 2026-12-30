//! A `Weak` that never had anything to refer to.
use std::cell::Cell;
use std::sync::{Arc, Weak};

/// Must be dropped.
pub struct Transaction {
    file: std::fs::File,
}

impl Drop for Transaction {
    fn drop(&mut self) {
        let _ = self.file.sync_all();
    }
}

#[derive(Clone, Debug)]
pub struct Writer(Weak<Transaction>);

#[derive(Clone, Debug, Default)]
pub struct Options {
    pub writer: Option<Writer>,
    pub name: String,
}

impl Options {
    pub fn is_open(&self) -> bool {
        match &self.writer {
            Some(writer) => writer.0.upgrade().is_some(),
            None => false,
        }
    }
}

pub fn never() -> Writer {
    Writer(Weak::new())
}

#[derive(Clone, Default)]
pub struct Seen(Weak<Cell<u32>>, u32);

pub fn counted(seen: &Seen) -> u32 {
    seen.0.upgrade().map_or(seen.1, |c| c.get())
}

/// It could show when the value ends.
pub fn lent(value: &Arc<u32>) -> Weak<u32> {
    Arc::downgrade(value)
}

#[test]
fn nothing_to_refer_to() {
    let mut options = Options { name: "a".to_owned(), ..Options::default() };
    assert!(!options.is_open());
    assert!(!options.clone().is_open());
    assert_eq!(format!("{options:?}"), "Options { writer: None, name: \"a\" }");
    options.writer = Some(never());
    assert!(!options.is_open());
    assert_eq!(format!("{options:?}"), "Options { writer: Some(Writer((Weak))), name: \"a\" }");
    let seen = Seen(Weak::new(), 4);
    assert_eq!(counted(&seen) + counted(&seen.clone()), 8);
}

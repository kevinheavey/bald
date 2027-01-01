//! Both copies can be empty. Exercise overlapping and disjoint shifts,
//! spare capacity, growth and a nontrivial, observable AsRef conversion.
use bstr::ByteVec;
use std::cell::Cell;

struct Source<'a> {
    bytes: &'a [u8],
    events: &'a Cell<usize>,
    reject: bool,
}

impl AsRef<[u8]> for Source<'_> {
    fn as_ref(&self) -> &[u8] {
        assert_eq!(self.events.get(), 0);
        self.events.set(1);
        assert!(!self.reject, "rejected before bounds check");
        self.bytes
    }
}

impl Drop for Source<'_> {
    fn drop(&mut self) {
        self.events.set(self.events.get() + 10);
    }
}

fn insert(before: &[u8], added: &[u8], at: usize, spare: bool) {
    let mut data = Vec::with_capacity(if spare { before.len() + added.len() + 13 } else { before.len() });
    data.extend_from_slice(before);
    let address = data.as_ptr();
    let capacity = data.capacity();
    let events = Cell::new(0);
    if spare {
        data.insert_str(at, Source { bytes: added, events: &events, reject: false });
        assert_eq!(events.get(), 11);
    } else {
        ByteVec::insert_str(&mut data, at, added);
    }
    if capacity - before.len() >= added.len() {
        assert!(address == data.as_ptr());
        assert_eq!(capacity, data.capacity());
    }
    assert!(data.capacity() >= data.len());
    assert_eq!(data.len(), before.len() + added.len());
    assert_eq!(&data[..at], &before[..at]);
    assert_eq!(&data[at..at + added.len()], added);
    assert_eq!(&data[at + added.len()..], &before[at..]);
    println!("{data:?}");
}

fn invalid(case: usize) {
    let events = Cell::new(0);
    let arg = Source { bytes: b"\xff\0", events: &events, reject: case == 3 };
    let mut data = vec![0xff, 0, b'!'];
    match case {
        0 => Vec::new().insert_str(1, b""),
        1 => data.insert_str(4, arg),
        2 => data.insert_str(usize::MAX, b"x"),
        3 => data.insert_str(4, arg),
        _ => panic!("unknown insertion"),
    }
}

fn main() {
    if let Some(case) = std::env::args().nth(1) {
        invalid(case.parse().unwrap());
        return;
    }
    let mut source = Vec::new();
    let mut target = Vec::new();
    for i in 0..=255u8 {
        target.push(i.wrapping_mul(143).wrapping_add(255));
        source.push(i ^ 0x80);
    }
    for spare in [false, true] {
        for len in 0..=24 {
            for at in 0..=len {
                for count in [0, 1, 2, 3, 7, 8, 9, 15, 16, 17, 32, 33] {
                    insert(&target[..len], &source[..count], at, spare);
                }
            }
        }
        for at in 0..256 {
            insert(&target[..255], &source[..=at], at, spare);
        }
    }
}

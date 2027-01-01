//! Passing a byte string as a generic input must retain the lifetime of
//! the original needle. Calling AsRef may itself have observable effects.
use bstr::{B, BStr, ByteSlice, Finder, FinderReverse};
use std::cell::Cell;

struct Counted<'a> {
    bytes: &'a [u8],
    calls: Cell<usize>,
}
impl AsRef<[u8]> for Counted<'_> {
    fn as_ref(&self) -> &[u8] {
        self.calls.set(self.calls.get() + 1);
        self.bytes
    }
}

fn finder(input: &[u8]) -> Finder<'_> {
    let view = BStr::new(input);
    Finder::new(BStr::new(view))
}

fn check(bytes: &[u8], input: &[u8]) {
    let counted = Counted { bytes: input, calls: Cell::new(0) };
    let needle = BStr::new(&counted);
    assert_eq!(counted.calls.get(), 1);
    assert_eq!(B(needle).as_ptr(), input.as_ptr());
    let f = finder(input);
    let r = FinderReverse::new(needle);
    assert_eq!(f.needle().as_ptr(), input.as_ptr());
    assert_eq!(r.needle().as_ptr(), input.as_ptr());
    let matches: Vec<_> = bytes.find_iter(needle).collect();
    let backwards: Vec<_> = bytes.rfind_iter(needle).collect();
    assert_eq!(matches.first().copied(), f.find(bytes));
    assert_eq!(backwards.first().copied(), r.rfind(bytes));
    let left: Vec<_> = bytes.split_str(needle).collect();
    let right: Vec<_> = bytes.rsplit_str(needle).collect();
    let head = bytes.split_once_str(needle);
    let tail = bytes.rsplit_once_str(needle);
    let limit = bytes.len() % 5;
    let first: Vec<_> = bytes.splitn_str(limit, needle).collect();
    let last: Vec<_> = bytes.rsplitn_str(limit, needle).collect();
    assert_eq!(left, bytes.split_str(&counted).collect::<Vec<_>>());
    assert_eq!(counted.calls.get(), 2);
    assert_eq!(right, bytes.rsplit_str(input).collect::<Vec<_>>());
    println!("{matches:?} {backwards:?} {left:?} {right:?} {head:?} {tail:?} {first:?} {last:?}");
}

fn main() {
    let mut bytes = Vec::new();
    for i in 0..80 {
        for needle in [B(""), B("a"), B("aba"), B("aa"), B("Ω"), B(b"\xff"), B(b"\0a"), &bytes[..i / 2]] {
            check(&bytes, needle);
        }
        bytes.push(b"abaa\xff\x00a\xce\xa9"[i % 9]);
    }
}

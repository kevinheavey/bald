//! A failing destination must see the same prefix through each owner.
use bstr::{BStr, BString, ByteSlice};
use std::borrow::Cow;
use std::fmt::{self, Debug, Display, Write};

struct Sink {
    bytes: Vec<u8>,
    limit: usize,
    failed: bool,
}

impl Write for Sink {
    fn write_str(&mut self, text: &str) -> fmt::Result {
        assert!(!self.failed);
        for &byte in text.as_bytes() {
            if self.bytes.len() == self.limit {
                self.failed = true;
                return Err(fmt::Error);
            }
            self.bytes.push(byte);
        }
        Ok(())
    }
}

fn write<T: Display + Debug>(value: &T, mode: u8, limit: usize) -> (Vec<u8>, bool) {
    let mut out = Sink { bytes: Vec::new(), limit, failed: false };
    let result = match mode {
        0 => write!(out, "{value}"),
        1 => write!(out, "{value:?}"),
        2 => write!(out, "{value:×^9}"),
        3 => write!(out, "{value:-<8}"),
        _ => write!(out, "{value:>9.2}"),
    };
    assert_eq!(out.failed, result.is_err());
    (out.bytes, result.is_err())
}

fn verify<T: Display + Debug>(value: &T, mode: u8, expected: &[u8]) {
    // Stop in the middle of each multibyte scalar, pad and escape.
    for n in 0..=expected.len() + 1 {
        let (prefix, failed) = write(value, mode, n);
        assert_eq!(failed, n < expected.len());
        assert_eq!(prefix, &expected[..n.min(expected.len())]);
    }
}

fn check(input: &[u8]) {
    let view = BStr::new(input);
    let mut mutable = input.to_vec();
    let unique = mutable.as_bstr_mut();
    let boxed: Box<BStr> = input.to_vec().into_boxed_slice().into();
    let vector = BString::from(input);
    let mut owned: Cow<'_, BStr> = Cow::Borrowed(view);
    let borrowed = std::mem::take(&mut owned);
    assert!(matches!(borrowed, Cow::Borrowed(_)));
    assert!(matches!(owned, Cow::Owned(_)));
    assert!(owned.is_empty());
    owned.to_mut().extend_from_slice(input);
    let address = owned.as_ptr();
    for mode in 0..5 {
        let (expected, failed) = write(&view, mode, usize::MAX);
        assert!(!failed);
        if mode == 0 {
            assert_eq!(expected, String::from_utf8_lossy(input).as_bytes());
        }
        verify(&view, mode, &expected);
        verify(&unique, mode, &expected);
        verify(&boxed, mode, &expected);
        verify(&vector, mode, &expected);
        verify(&borrowed, mode, &expected);
        verify(&owned, mode, &expected);
        println!("{mode} {input:?} {expected:?}");
    }
    assert_eq!(owned.as_ptr(), address);
    assert_eq!(mutable, input);
}

fn main() {
    for input in [
        b"".as_slice(),
        b"abc",
        b"\0\n\"\\\x7f",
        b"ab\xf0(\x8c\xbc",
        b"\xef\xbf\xbd",
        b"\xff",
        b"\xc3\xa9",
        b"\xc0\xaf",
        b"\xe2\x82",
        b"\xed\xa0\x80",
        b"\xf0\x9f\x92\xa9",
        b"\xf4\x90\x80\x80",
    ] {
        check(input);
    }
    for b in 0..=255 {
        check(&[b, b'\'', b ^ 0x80, b'\n', 0, b'\\', 0xff]);
    }
}

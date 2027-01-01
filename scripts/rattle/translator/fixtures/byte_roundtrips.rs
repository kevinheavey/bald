//! On Unix these conversions keep arbitrary bytes, even when the input
//! cannot be converted to Unicode. Retain spare capacity through a failed
//! conversion and check both the allocation and the reported error.
use bstr::{BStr, BString, ByteSlice, ByteVec};
use std::borrow::Cow;
use std::ffi::OsStr;
use std::path::Path;

fn path(input: &BStr) -> &Path {
    input.to_path().unwrap()
}

fn os(input: &BStr) -> &OsStr {
    input.to_os_str().unwrap()
}

fn owned(input: &[u8]) -> Cow<'static, OsStr> {
    Cow::Owned(input.to_vec().into_os_string().unwrap())
}

fn collect<'a>(a: &'a BStr, b: &'a BStr) -> BString {
    <BString as FromIterator<&'a BStr>>::from_iter([a, b])
}

fn check(input: &[u8]) {
    let mut buffer = Vec::with_capacity(input.len() + 137);
    buffer.extend_from_slice(input);
    let address = buffer.as_ptr();
    let room = buffer.capacity();
    let value = BString::from(buffer);
    let view = value.as_bstr();
    let text: Result<&str, _> = (&value).try_into();
    let alias: Result<&str, _> = view.try_into();
    assert_eq!(alias, text);
    assert_eq!(String::try_from(view).as_deref(), text.as_ref().map(|v| *v));
    let from_path = <[u8]>::from_path(path(view)).unwrap();
    let from_os = <[u8]>::from_os_str(os(view)).unwrap();
    assert_eq!(address, from_path.as_ptr());
    assert_eq!(address, from_os.as_ptr());
    assert_eq!(from_os, input);
    let lossy = Vec::from_path_lossy(path(view));
    assert!(matches!(lossy, Cow::Borrowed(_)));
    assert_eq!(lossy.as_ptr(), address);
    let again = view.to_os_str_lossy();
    assert!(matches!(again, Cow::Borrowed(_)));
    assert_eq!(<[u8]>::from_os_str(&again).unwrap().as_ptr(), address);
    assert_eq!(<[u8]>::from_os_str(&owned(input)).unwrap(), input);
    let joined = collect(view, &view[input.len().min(1)..]);
    let parts = [view, input.as_bstr(), view];
    let copied: BString = parts.into_iter().map(BStr::to_owned).collect();
    assert_eq!(copied.as_slice(), input.repeat(3));
    assert_eq!(joined.as_slice(), [input, &input[input.len().min(1)..]].concat());
    let valid = text.is_ok();
    if let Ok(s) = text {
        assert_eq!(s.as_ptr(), address);
        let chars: BString = s.chars().collect();
        let words: BString = ["", s, ""].into_iter().collect();
        let parsed: BString = s.parse().unwrap();
        assert_eq!(chars, words);
        assert_eq!(chars, parsed);
        assert_eq!(words, view);
    }
    let raw = match String::try_from(value) {
        Ok(string) => {
            assert!(valid);
            assert_eq!(address, string.as_ptr());
            Vec::from(BString::from(string))
        }
        Err(failure) => {
            assert!(!valid);
            let reference = std::str::from_utf8(input).unwrap_err();
            assert_eq!(failure.utf8_error().valid_up_to(), reference.valid_up_to());
            assert_eq!(failure.utf8_error().error_len(), reference.error_len());
            assert_eq!(failure.as_bytes().as_ptr(), address);
            failure.into_vec()
        }
    };
    let raw = Vec::from_os_string(raw.into_os_string().unwrap()).unwrap();
    let raw = Vec::from_path_buf(raw.into_path_buf().unwrap()).unwrap();
    assert_eq!(raw.as_ptr(), address);
    assert_eq!(raw.capacity(), room);
    assert_eq!(raw, input);
    let decoded = raw.into_string_lossy();
    assert_eq!(decoded, String::from_utf8_lossy(input));
    if valid {
        assert_eq!(decoded.as_ptr(), address);
    }
    println!("{valid} {joined:?} {copied:?} {:?}", decoded.as_bytes());
}

fn main() {
    for sample in [
        b"".as_slice(),
        b"\0",
        b"/./a\0/../z",
        b"\xed\xa0\x80",
        b"\xf4\x90\x80\x80",
        b"\xf0\x9f\x99\x82",
        b"\xef\xbf\xbd",
    ] {
        check(sample);
    }
    for byte in 0..=255u8 {
        check(&[byte]);
        check(&[b'/', 0xc2, byte, b'/', b'a', 0]);
        check(&[b'x', 0xe0, byte, 0x80, b'/', 0]);
        check(&[0xf0, byte, 0x8a, 0x80, 0xe1, 0x80]);
        check(&[0xf4, byte, 0x8a, 0x80, 0, byte]);
    }
}

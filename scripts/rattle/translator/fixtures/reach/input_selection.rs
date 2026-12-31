//! Check every visited (directory, filename), including the last unsuccessful
//! lookup before a success. The callbacks are deliberately stateful.
use std::ffi::OsStr;
use std::os::unix::ffi::OsStrExt;

fn text(name: &str, only: bool, first: &str, second: Option<&str>) -> usize {
    let count = if second.is_some() { 6 } else { 3 };
    let mut total = 0;
    for stop in 0..=count {
        let mut visits = 0;
        let result = bald_input_selection::find([9u8, 3, 5], name, only, |dir, file| {
            let index = if second.is_some() { visits / 2 } else { visits };
            assert_eq!(dir, [9u8, 3, 5][index]);
            if let Some(other) = second
                && visits % 2 == 1
            {
                assert_eq!(file, other);
            } else {
                assert_eq!(file, first);
            }
            visits += 1;
            if visits == stop { Some(dir) } else { None }
        });
        if stop == 0 {
            assert_eq!(visits, count);
            assert_eq!(result, None);
        } else {
            let index = if second.is_some() { (stop - 1) / 2 } else { stop - 1 };
            assert_eq!(visits, stop);
            assert_eq!(result, Some([9u8, 3, 5][index]));
        }
        total += visits;
    }
    total
}

fn native(name: &[u8], only: bool, first: &[u8], second: Option<&[u8]>) -> usize {
    let count = if second.is_some() { 6 } else { 3 };
    let mut total = 0;
    for stop in 0..=count {
        let mut visits = 0;
        let result = bald_input_selection::find_native([9u8, 3, 5], OsStr::from_bytes(name), only, |dir, file| {
            let index = if second.is_some() { visits / 2 } else { visits };
            assert_eq!(dir, [9u8, 3, 5][index]);
            if let Some(other) = second
                && visits % 2 == 1
            {
                assert_eq!(file.as_bytes(), other);
            } else {
                assert_eq!(file.as_bytes(), first);
            }
            visits += 1;
            if visits == stop { Some(dir) } else { None }
        });
        if stop == 0 {
            assert_eq!(visits, count);
            assert_eq!(result, None);
        } else {
            let index = if second.is_some() { (stop - 1) / 2 } else { stop - 1 };
            assert_eq!(visits, stop);
            assert_eq!(result, Some([9u8, 3, 5][index]));
        }
        total += visits;
    }
    total
}

fn main() {
    let mut total = text("foo", false, "libfoo.so", Some("libfoo.a"));
    total += text("ß", true, "libß.a", None);
    total += text(":exact.o", false, "exact.o", None);
    total += text(":", true, "", None);
    total += text("", false, "lib.so", Some("lib.a"));
    total += native(b"u\xff", false, b"libu\xff.so", Some(b"libu\xff.a"));
    total += native(b"o\0x", true, b"libo\0x.a", None);
    total += native(b":\xfe/x", false, b"\xfe/x", None);
    total += native(b":", true, b"", None);
    total += native(b"", false, b"lib.so", Some(b"lib.a"));
    assert_eq!(total, 162);
    assert_eq!(bald_input_selection::find([] as [u8; 0], "x", false, |_, _| Some(1u8)), None);
    assert_eq!(bald_input_selection::find_native([] as [u8; 0], OsStr::new("x"), false, |_, _| Some(1u8)), None);
    println!("input-selection cases=54 visits={}", total);
}

//! Text that one branch of an `if` checks and the value of the `if` refers to.
use std::borrow::Cow;

fn restore(bytes: &[u8]) -> Cow<'_, [u8]> {
    if bytes.contains(&b'_') {
        Cow::Owned(bytes.iter().map(|&b| if b == b'_' { 0xff } else { b.to_ascii_uppercase() }).collect())
    } else if bytes.contains(&b'+') {
        Cow::Owned(bytes.iter().map(|&b| b.to_ascii_uppercase()).collect())
    } else {
        Cow::Borrowed(bytes)
    }
}

/// Cut where a character starts.
fn cut(line: &str, room: usize) -> Vec<u8> {
    let command = restore(line.as_bytes());
    let mut len = command.len().min(room);
    let text = if matches!(command, Cow::Borrowed(_)) { Some(line) } else { std::str::from_utf8(&command).ok() };
    if let Some(text) = text {
        while !text.is_char_boundary(len) {
            len -= 1;
        }
    }
    command[..len].to_vec()
}

fn name(bytes: &[u8], known: &str) -> usize {
    let text = if bytes.is_empty() {
        known
    } else if bytes[0] == b'=' {
        std::str::from_utf8(&bytes[1..]).unwrap_or("?")
    } else {
        std::str::from_utf8(bytes).unwrap()
    };
    text.chars().count()
}

fn in_a_loop(all: &[&[u8]]) -> Vec<usize> {
    let mut sizes = Vec::new();
    for bytes in all {
        let text = if bytes.len() > 9 { None } else { std::str::from_utf8(bytes).ok() };
        sizes.push(text.map_or(99, |t| t.trim().len()));
    }
    sizes
}

#[test]
fn cuts() {
    assert_eq!(cut("abc", 2), b"ab");
    assert_eq!(cut("aéc", 2), b"a");
    assert_eq!(cut("+é", 2), b"+");
    assert_eq!(cut("+é", 3), "+é".as_bytes());
    assert_eq!(cut("é_", 1), [0xc3]);
    assert_eq!(cut("", 1), b"");
}

#[test]
fn names() {
    assert_eq!(name(b"", "abcd"), 4);
    assert_eq!(name("=éé".as_bytes(), ""), 2);
    assert_eq!(name(b"=\xff\xff", ""), 1);
    assert_eq!(name("éa".as_bytes(), ""), 2);
}

#[test]
#[should_panic(expected = "Utf8Error")]
fn not_text() {
    name(b"\xff", "");
}

#[test]
fn turns() {
    assert_eq!(in_a_loop(&[b" a ", b"\xff", b"0123456789", b"", b"bc"]), [1, 99, 99, 0, 2]);
}

/// A list is read again while another refers to its items.
fn read_again(all: Vec<Vec<u32>>) -> u32 {
    let parts: Vec<&[u32]> = all.iter().map(Vec::as_slice).collect();
    let mut sum = 0;
    for (at, x) in all.iter().flatten().enumerate() {
        sum += at as u32 * x;
    }
    for one in &all {
        sum += one.len() as u32;
    }
    sum * 10 + parts.len() as u32
}

#[test]
fn twice() {
    assert_eq!(read_again(vec![vec![1, 2], vec![], vec![3]]), 113);
}

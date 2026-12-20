//! Replay the canonical wire bytes through the full and borrowed-span readers.
use bald_response_bytes::quoting::{
    PosixByte, Word, posix_byte_kind, posix_word, response_word, windows_word, write_argument,
};
use std::io::{self, BufRead};

fn field(s: &str) -> Vec<u8> {
    if s.is_empty() {
        return Vec::new();
    }
    s.split(',').map(|b| b.parse().unwrap()).collect()
}

fn check<const GNU: bool>(args: &[&[u8]], windows: bool, expected: &[u8]) {
    let mut bytes = Vec::new();
    let mut ends = Vec::new();
    for word in args {
        write_argument(&mut bytes, word, windows);
        ends.push(bytes.len() - 1);
    }
    assert_eq!(bytes, expected, "writer, Windows={windows}, argv={args:?}");
    let mut decoded = Vec::new();
    let mut cursor = 0;
    for (word, end) in args.iter().zip(ends) {
        let mut full = Vec::new();
        let used = if windows {
            windows_word(&bytes[cursor..], &mut full)
        } else {
            posix_word::<GNU>(&bytes[cursor..], &mut full)
        };
        assert_eq!(cursor + used, end);
        assert_eq!(&full, word);
        let span = response_word::<GNU>(&bytes, cursor, &mut cursor, windows, &mut decoded);
        let text = match span {
            Word::Input(r) => &bytes[r],
            Word::Decoded(r) => &decoded[r],
        };
        assert_eq!(&text, word);
        assert_eq!(cursor, end);
        assert_eq!(bytes[cursor], b'\n');
        cursor += 1;
    }
    assert_eq!(cursor, bytes.len());
}

fn check_table<const GNU: bool>(row: &str) {
    let expected = field(row);
    assert_eq!(expected.len(), 256);
    for byte in u8::MIN..=u8::MAX {
        let actual = match posix_byte_kind::<GNU>(byte) {
            PosixByte::Plain => 0,
            PosixByte::Space => 1,
            PosixByte::Syntax => 2,
        };
        let kind = expected[usize::from(byte)];
        assert_eq!(actual, kind, "POSIX byte {byte}, GNU={GNU}");
        assert_eq!(bald_response_bytes::response_whitespace(byte, GNU), kind == 1);
    }
}

fn main() {
    let mut rows = io::stdin().lock().lines().map(Result::unwrap);
    check_table::<false>(&rows.next().unwrap());
    check_table::<true>(&rows.next().unwrap());
    println!("Response classification: all 256 byte values agree in both modes");
    let mut count = 0;
    for row in rows {
        let mut columns = row.split('\t').map(field);
        let word = columns.next().unwrap();
        let posix = columns.next().unwrap();
        let windows = columns.next().unwrap();
        assert!(columns.next().is_none());
        let args: &[&[u8]] = &[b"", &word, b"-r", &word];
        check::<false>(args, false, &posix);
        check::<true>(args, false, &posix);
        check::<false>(args, true, &windows);
        count += 1;
    }
    assert_eq!(count, 1 + 255 + 15 * 15 + 15 * 15 * 15 + 2 * 65);
    println!("Response quoting: {} round trips agree", 3 * count);
}

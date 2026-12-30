//! UTF-16, tables that are compared, and `Read::read_exact`.
use std::collections::{HashMap, HashSet};
use std::fs::File;
use std::io::{Read, Write};

type Run = (u8, Vec<u8>);

fn units(text: &str) -> Vec<u16> {
    text.encode_utf16().collect()
}
fn read(bytes: &[u8]) -> Option<String> {
    let units = bytes.as_chunks::<2>().0;
    char::decode_utf16(units.iter().copied().map(u16::from_le_bytes)).collect::<Result<_, _>>().ok()
}

#[test]
fn utf16() {
    assert_eq!(units("aé東🦀"), [0x61, 0xe9, 0x6771, 0xd83e, 0xdd80]);
    let mut bytes = b"\0\0".to_vec();
    bytes.extend("\0x🦀".encode_utf16().flat_map(u16::to_le_bytes));
    assert_eq!(bytes, [0, 0, 0, 0, 0x78, 0, 0x3e, 0xd8, 0x80, 0xdd]);
    assert_eq!(read(&bytes).as_deref(), Some("\0\0x🦀"));
    assert_eq!(read(&bytes[..9]), None);
    assert_eq!((read(&[]), read(&[0x80, 0xdd])), (Some(String::new()), None));
    bytes.extend(b"!!".to_vec());
    assert_eq!(bytes.split_off(10), b"!!");
    assert_eq!("東".encode_utf16().map(u32::from).sum::<u32>(), 0x6771);
    assert_eq!(String::from_utf16(&units("z🦀")).unwrap(), "z🦀");
    assert!(String::from_utf16(&[0x61, 0xd83e]).is_err());
    assert_eq!(String::from_utf16_lossy(&[0xd83e, 0x61, 0xdd80, 0xdd80]), "\u{fffd}a\u{fffd}\u{fffd}");
    let wrong = char::decode_utf16([0x61, 0xd83e, 0x62, 0xdd80].iter().copied()).collect::<Result<String, _>>();
    assert_eq!(wrong.map_err(|e| e.unpaired_surrogate()), Err(0xd83e));
    let error = char::decode_utf16([0xdd80].iter().copied()).collect::<Result<String, _>>().unwrap_err();
    assert_eq!(
        format!("{error:?} {error:#?}"),
        "DecodeUtf16Error { code: 56704 } DecodeUtf16Error {\n    code: 56704,\n}"
    );
    let error = String::from_utf16(&[0xdd80]).unwrap_err();
    assert_eq!(
        format!("{error} {error:#?}"),
        "invalid utf-16: lone surrogate found FromUtf16Error {\n    kind: LoneSurrogate,\n}"
    );
}
#[test]
#[should_panic(expected = "FromUtf16Error { kind: LoneSurrogate }")]
fn wrong_units() {
    let _ = String::from_utf16(&[0xdd80]).unwrap();
}

#[derive(Debug, PartialEq)]
struct Held {
    runs: HashSet<Run>,
}
pub fn arrays() -> usize {
    HashSet::from([[1u8, 2], [3, 4]]).len()
}
fn runs(list: &[u8]) -> Option<HashSet<Run>> {
    (!list.is_empty()).then(|| list.iter().map(|&n| (n, vec![n + 1; 3])).collect())
}
#[test]
fn tables() {
    assert_eq!(arrays(), 2);
    assert_eq!(runs(&[1, 2, 3]), Some(HashSet::from([(3, vec![4; 3]), (1, vec![2; 3]), (2, vec![3; 3])])));
    assert_ne!(runs(&[1, 2]), runs(&[1, 3]));
    assert_ne!(runs(&[1, 2]), runs(&[1]));
    assert_eq!(runs(&[]), None);
    let (a, b) = (
        HashMap::from([(1u32, "one".to_owned()), (2, "two".to_owned())]),
        HashMap::from([(2u32, "two".to_owned()), (1, "one".to_owned())]),
    );
    assert!(a == b);
    let c = HashMap::from([(1u32, "one".to_owned()), (2, "zwei".to_owned())]);
    assert!(a != c);
}
#[test]
#[should_panic(expected = "left: Some({(1, [2, 2, 2])})\n right: None")]
fn a_set_in_a_message() {
    assert_eq!(runs(&[1]), None);
}

#[test]
fn whole_buffers() {
    let folder = tempfile::tempdir().unwrap();
    let path = folder.path().join("a");
    File::create(&path).unwrap().write_all(b"0123456789").unwrap();
    let mut file = File::open(&path).unwrap();
    let mut head = [0; 4];
    file.read_exact(&mut head).unwrap();
    assert_eq!(&head, b"0123");
    file.read_exact(&mut head[1..3]).unwrap();
    assert_eq!(&head, b"0453");
    file.read_exact(&mut []).unwrap();
    let error = file.read_exact(&mut [0; 5]).unwrap_err();
    assert_eq!(
        (error.kind(), error.to_string()),
        (std::io::ErrorKind::UnexpectedEof, "failed to fill whole buffer".to_owned())
    );
}

#[test]
fn small_letters() {
    let mut text = "ÀB c/OPT".to_owned();
    text.make_ascii_lowercase();
    let other = text.clone();
    text.make_ascii_uppercase();
    assert_eq!((&other[..], &text[..]), ("Àb c/opt", "ÀB C/OPT"));
    let fields = other.split(' ').skip(1).collect::<HashSet<_>>();
    assert!(fields.contains(format!("c/{}", "opt").as_str()) && !fields.contains("C"));
}

// These could show the order, or what was made too early.
pub fn shown(set: &HashSet<u32>) -> String {
    format!("{set:?}")
}
type Fixed = HashSet<u32, std::hash::BuildHasherDefault<std::hash::DefaultHasher>>;
#[test]
#[should_panic]
fn a_fixed_order() {
    let set: Fixed = [1, 2, 3].into_iter().collect();
    assert_eq!(set, Fixed::default());
}
pub fn early(units: &[u16], limit: u16) -> Option<String> {
    char::decode_utf16(units.iter().map(|&u| u.checked_sub(limit).unwrap())).collect::<Result<_, _>>().ok()
}
pub fn from_second(text: &mut str) {
    text[1..].make_ascii_lowercase();
}

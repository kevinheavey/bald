//! `memchr`, `bstr` and `twox-hash`.
use bstr::{BStr, BString, ByteSlice};
use memchr::memmem;
use std::collections::{BTreeMap, HashMap};
use std::hash::Hasher;
use twox_hash::{XxHash3_64, XxHash3_128};

const TEXT: &[u8] = b"one, two; three, two: 2 and a last two";

#[test]
fn single_bytes() {
    assert_eq!(memchr::memchr2(b';', b',', TEXT), Some(3));
    assert_eq!(memchr::memchr2(b'!', b'?', TEXT), None);
    assert_eq!(memchr::memchr3(b';', b':', b'2', TEXT), Some(8));
    assert_eq!(memchr::memchr3(b'!', b'?', b'2', b"a2?"), Some(1));
    assert_eq!(memchr::memchr3(1, 2, 3, b""), None);
    assert_eq!(memchr::memrchr2(b';', b',', TEXT), Some(15));
    assert_eq!(memchr::memrchr2(b'x', b'y', b"yabc"), Some(0));
    assert_eq!(memchr::memrchr2(b'x', b'y', b"abc"), None);
    assert_eq!(memchr::memchr3_iter(b';', b',', b':', TEXT).collect::<Vec<_>>(), [3, 8, 15, 20]);
    assert_eq!(memchr::memchr3_iter(b'a', b'a', b'a', b"aa").count(), 2);
}

fn places(text: &[u8], wanted: &[u8]) -> Vec<usize> {
    memmem::find_iter(text, wanted).collect()
}
#[test]
fn many_bytes() {
    assert_eq!(memmem::find(TEXT, b"two"), Some(5));
    assert_eq!(memmem::find(TEXT, b"twoo"), None);
    assert_eq!(memmem::find(b"tw", b"two"), None);
    assert_eq!(memmem::find(TEXT, b""), Some(0));
    assert_eq!(memmem::find(b"", b""), Some(0));
    assert_eq!(memmem::rfind(TEXT, b"two"), Some(35));
    assert_eq!(memmem::rfind(b"abc", b""), Some(3));
    assert_eq!(places(TEXT, b"two"), [5, 17, 35]);
    // They don't overlap.
    assert_eq!(places(b"aaaaa", b"aa"), [0, 2]);
    assert_eq!(places(b"abc", b""), [0, 1, 2, 3]);
    assert_eq!(places(b"", b"a"), []);
    assert_eq!(places(b"a", b"a"), [0]);
    let name = "two".to_owned();
    let finder = memmem::Finder::new(&name);
    assert_eq!(finder.find(&TEXT[6..]), Some(11));
    assert_eq!(finder.find(b"to"), None);
    let mut found = finder.find_iter(TEXT);
    assert_eq!((found.next(), found.next()), (Some(5), Some(17)));
    let finders = [memmem::Finder::new(b"three"), memmem::Finder::new(b"four")];
    assert_eq!(finders.iter().map(|f| f.find(TEXT).is_some()).collect::<Vec<_>>(), [true, false]);
}

#[derive(Clone)]
struct Pieces {
    of: Vec<memmem::Finder<'static>>,
}
impl Pieces {
    fn new(text: &str) -> Self {
        let parts = text.as_bytes().split(|&b| b == b'*').filter(|p| !p.is_empty());
        Pieces { of: parts.map(|p| memmem::Finder::new(p).into_owned()).collect() }
    }
    fn matches(&self, mut text: &[u8]) -> bool {
        for piece in &self.of {
            let Some(at) = piece.find(text) else { return false };
            text = &text[at + piece.needle().len()..];
        }
        true
    }
}
#[test]
fn owned_finders() {
    let pieces = {
        let text = "*two**three*".to_owned();
        Pieces::new(&text)
    };
    let copy = pieces.clone();
    assert!(pieces.matches(TEXT) && copy.matches(b"twothree") && !copy.matches(b"threetwo"));
    let first = copy.of.into_iter().next().unwrap();
    let lent = first.as_ref();
    assert_eq!((lent.needle(), first.find_iter(b"twotwo").count()), (&b"two"[..], 2));
}

fn bytes(count: usize) -> Vec<u8> {
    (0..count).map(|i| (i * i / 7 + i) as u8).collect()
}
/// Every length at which another formula begins, and those around it.
const LENGTHS: [usize; 34] = [
    0, 1, 2, 3, 4, 5, 7, 8, 9, 15, 16, 17, 31, 32, 33, 64, 65, 96, 97, 128, 129, 143, 144, 161, 239, 240, 241, 256,
    1023, 1024, 1025, 1088, 2048, 5000,
];
#[test]
fn hashes_of_64_bits() {
    let bytes = bytes(5000);
    let mut all = 0u64;
    for len in LENGTHS {
        all = all.rotate_left(9) ^ XxHash3_64::oneshot(&bytes[..len]);
        all = all.rotate_left(9) ^ XxHash3_64::oneshot_with_seed(0x9876_5432_10fe_dcba, &bytes[..len]);
    }
    assert_eq!(all, 11952177322330360138);
}
#[test]
fn hashes_in_parts() {
    let bytes = bytes(5000);
    for len in LENGTHS {
        for step in [1, 63, 64, 1000, 1024, 1025, 5000] {
            let mut narrow = XxHash3_64::default();
            let mut wide = XxHash3_128::new();
            let mut seeded = XxHash3_128::with_seed(7);
            for part in bytes[..len].chunks(step) {
                narrow.write(part);
                wide.write(part);
                seeded.write(part);
            }
            wide.write(b"");
            assert_eq!(narrow.finish(), XxHash3_64::oneshot(&bytes[..len]));
            assert_eq!(wide.finish_128(), XxHash3_128::oneshot(&bytes[..len]));
            assert_eq!(seeded.finish_128(), XxHash3_128::oneshot_with_seed(7, &bytes[..len]));
        }
    }
    let mut hash = twox_hash::xxhash3_128::RawHasher::new(twox_hash::xxhash3_128::SecretBuffer::default());
    hash.write(&[4, 3]);
    hash.write(&[2, 1, 5]);
    assert_eq!(hash.finish_128(), XxHash3_128::oneshot(&[4, 3, 2, 1, 5]));
    let mut numbers = XxHash3_64::default();
    numbers.write_u32(0x0102_0304);
    numbers.write_u8(5);
    assert_eq!(numbers.finish(), XxHash3_64::oneshot(&[4, 3, 2, 1, 5]));
    // A result can be taken along the way.
    let first = hash.finish_128();
    hash.write(&[6]);
    assert!(hash.finish_128() != first);
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Default)]
struct Import {
    dll: BString,
    alias: Option<BString>,
    at: u32,
}
fn label(name: Option<&BStr>) -> &BStr {
    name.unwrap_or(b"none".as_bstr())
}
#[test]
fn text_of_bytes() {
    let import = Import { dll: BString::from("a.dll"), alias: Some(BString::from(b"x\xff".to_vec())), at: 1 };
    let other = Import { dll: BString::from(b"a.dlk".as_slice()), ..import.clone() };
    assert!(other < import && other != import);
    assert_eq!(Import::default().dll, "");
    assert_eq!(import.dll, "a.dll");
    assert_eq!(import.dll.as_slice(), b"a.dll");
    assert_eq!(import.dll.len(), 5);
    assert!(import.dll.ends_with(b".dll") && import.dll[0] == b'a');
    assert_eq!(format!("{} {}", import.dll, label(import.alias.as_ref().map(|a| a.as_bstr()))), "a.dll x\u{fffd}");
    assert_eq!(label(None), "none");
    assert_eq!(format!("{import:?}"), r#"Import { dll: "a.dll", alias: Some("x\xff"), at: 1 }"#);
    let odd = BStr::new(b"q\"'\\\0\x01\x1f\x7f\t\n\xf0\x90a\xe2\x82\xac\xef\xbf\xbd\xc0");
    assert_eq!(format!("{odd:?}"), "\"q\\\"\\'\\\\\\0\\x01\\x1f\\x7f\\t\\n\\xf0\\x90a\u{20ac}\u{fffd}\\xc0\"");
    assert_eq!(format!("{odd}"), "q\"'\\\0\x01\x1f\x7f\t\n\u{fffd}a\u{20ac}\u{fffd}\u{fffd}");
    let mut longer = import.dll.clone();
    longer.push(b'!');
    longer.extend_from_slice(b"?");
    assert_eq!(longer, "a.dll!?");
    assert_eq!(bstr::concat([b"__imp_".as_slice(), longer.as_slice()]), b"__imp_a.dll!?");
    assert_eq!(odd.to_owned().len(), odd.len());
}
#[test]
fn keys() {
    let mut slots: HashMap<BString, u64> = HashMap::new();
    slots.insert(BString::from("a"), 1);
    slots.insert(BString::from(b"b".as_slice()), 2);
    assert_eq!(slots.get(b"b".as_slice()), Some(&2));
    assert_eq!(slots.get(b"b".as_bstr()), Some(&2));
    assert!(!slots.contains_key(b"c".as_slice()));
    let mut tree: BTreeMap<BString, u64> = BTreeMap::new();
    *tree.entry(BString::from("z")).or_default() += 1;
    *tree.entry(BString::from("a")).or_default() += 2;
    assert_eq!(tree.iter().map(|(k, v)| format!("{k}{v}")).collect::<String>(), "a2z1");
    let mut names = vec![b"b".as_bstr(), b"\xff".as_bstr(), b"".as_bstr()];
    names.sort();
    assert_eq!(names, [b"".as_bstr(), b"b".as_bstr(), b"\xff".as_bstr()]);
}

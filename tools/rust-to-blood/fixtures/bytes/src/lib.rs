//! `bstr`'s `BString` and `BStr`.
use bstr::{BStr, BString, ByteSlice};
use std::collections::{BTreeMap, BTreeSet, HashMap};

#[derive(Clone, Debug, Default, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Import {
    pub dll: BString,
    pub name: Option<BString>,
}

impl Import {
    fn shown(&self) -> &BStr {
        self.name.as_ref().unwrap_or(&self.dll).as_bstr()
    }
}

fn stripped(name: &BStr) -> &BStr {
    if name.first().is_some_and(|b| *b == b'_') { name[1..].as_bstr() } else { name }
}

fn import(dll: &str, name: Option<&[u8]>) -> Import {
    Import { dll: BString::from(dll), name: name.map(BString::from) }
}

#[test]
fn shown() {
    let a = import("a.dll", Some(b"x\0\x01'\"\\\n\xff\xc3\xa9\xe2\x82z"));
    assert_eq!(
        format!("{a:?}"),
        "Import { dll: \"a.dll\", name: Some(\"x\\0\\x01\\'\\\"\\\\\\n\\xffé\\xe2\\x82z\") }"
    );
    assert_eq!(format!("{} {}", a.dll, a.shown()), "a.dll x\0\u{1}'\"\\\n\u{fffd}é\u{fffd}z");
}

#[test]
fn used_as_bytes() {
    let mut a = import("_a", None);
    a.dll.push(b'b');
    a.dll.extend_from_slice(b"cd");
    assert_eq!(a.dll, "_abcd");
    assert_eq!(a.dll, b"_abcd"[..]);
    assert_eq!((a.dll.len(), stripped(a.shown()), a.shown().starts_with(b"_a")), (5, BStr::new("abcd"), true));
    assert_eq!(stripped(b"x_".as_bstr()).as_bytes(), b"x_");
    assert_eq!(a.shown().to_owned(), a.dll);
    assert!(import("a", None) < import("b", None) && a != Import::default());
}

#[test]
fn keys() {
    let mut hashed: HashMap<BString, u32> = HashMap::new();
    hashed.insert(BString::from("one"), 1);
    *hashed.entry(b"two".as_bstr().to_owned()).or_default() += 2;
    assert_eq!((hashed.get(b"one".as_slice()), hashed.get(b"two".as_bstr()), hashed.contains_key("x".as_bytes())), (Some(&1), Some(&2), false));
    let sorted: BTreeSet<BString> = hashed.keys().cloned().collect();
    assert_eq!(sorted.first(), Some(&BString::from("one")));
    let mut tree = BTreeMap::new();
    tree.insert(b"b".as_bstr(), 1);
    tree.insert(b"a".as_bstr(), 2);
    assert_eq!(tree.into_iter().collect::<Vec<_>>(), [(BStr::new("a"), 2), (BStr::new("b"), 1)]);
}

#[test]
fn small_functions() {
    let find = |text: &[u8]| memchr::memchr2(b'/', b'\\', text);
    assert_eq!((find(b"a\\b/"), find(b"/"), find(b"ab"), find(b"")), (Some(1), Some(0), None, None));
    let parsed = |text: &str| text.parse::<u8>();
    assert!(parsed("300").is_err_and(|e| e.to_string().contains("too large")));
    assert!(!parsed("x").is_err_and(|e| e.to_string().is_empty()) && !parsed("3").is_err_and(|_| true));
    let made: Result<u8, String> = Err("no".into());
    assert!(made.as_ref().is_err_and(|e| e == "no") && made.is_err_and(|e| e.len() == 2));
}

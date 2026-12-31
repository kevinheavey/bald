//! Borrowed and owned linker-script identities, including invalid UTF-8.
use bald_script_name::Name;
use std::collections::BTreeMap;

#[inline(never)]
fn compare_text(a: &Name, b: &str) -> bool {
    a == b
}

#[inline(never)]
fn compare_bytes(a: &Name, b: &[u8]) -> bool {
    a == b
}

fn observe(bytes: &[u8], text: &str) {
    let mut a = Name::from(bytes);
    let mut v = text.as_bytes().to_vec();
    let part = text.as_bytes();
    let matching = bytes == part;
    let mut names = BTreeMap::new();
    names.insert(a.clone(), 41);
    assert_eq!(names.get(bytes), Some(&41));
    assert_eq!(names.get(part).is_some(), matching);
    assert_eq!(compare_text(&a, text), matching);
    assert_eq!(compare_bytes(&a, part), matching);
    assert_eq!(a == text, matching);
    assert_eq!(a == *text, matching);
    assert_eq!(a == text.to_owned(), matching);
    assert_eq!(a == *part, matching);
    assert_eq!(a == part, matching);
    assert_eq!(&mut a == text, matching);
    assert_eq!(&mut a == part, matching);
    assert_eq!(&a == v.as_mut_slice(), matching);
    assert_eq!(&mut a == v.as_mut_slice(), matching);
    assert_eq!(a.as_bytes(), bytes);
    let mut start = 0;
    while start < bytes.len() && bytes[start] == b'_' {
        start += 1;
    }
    assert_eq!(a.strip_leading_underscores(), &bytes[start..]);
    assert_eq!(a.is_empty(), bytes.is_empty());
    println!("{} {} {:?} {:?}", matching, a.starts_with("__"), a, a.to_string());
    assert_eq!(a.into_bytes(), bytes);
}

fn main() {
    for word in ["", "alpha", "__global", "é", "γ", "\0", "🙂"] {
        observe(word.as_bytes(), word);
        observe(word.as_bytes(), "__other");
    }
    for byte in 0u8..=u8::MAX {
        observe(&[b'_', b'_', byte, b'!'], "__a!");
    }
}

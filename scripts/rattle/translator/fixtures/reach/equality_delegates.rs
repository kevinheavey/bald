pub struct Name(pub Vec<u8>);

fn matches_name(name: &Name, text: &str) -> bool {
    name.0.as_slice() == text.as_bytes()
}
fn matches_bytes(bytes: &[u8], name: &Name) -> bool {
    bytes == name.0.as_slice()
}

impl PartialEq<str> for Name {
    fn eq(&self, x: &str) -> bool {
        matches_name(self, x)
    }
}
impl PartialEq<&str> for Name {
    fn eq(&self, text: &&str) -> bool {
        matches_name(self, *text)
    }
}
impl PartialEq<Name> for str {
    fn eq(&self, name: &Name) -> bool {
        matches_name(name, self)
    }
}
impl PartialEq<Name> for &str {
    fn eq(&self, name: &Name) -> bool {
        matches_name(name, *self)
    }
}

impl PartialEq<[u8]> for Name {
    fn eq(&self, b: &[u8]) -> bool {
        matches_bytes(b, self)
    }
}
impl PartialEq<&[u8]> for Name {
    fn eq(&self, b: &&[u8]) -> bool {
        matches_bytes(*b, self)
    }
}
impl PartialEq<Name> for [u8] {
    fn eq(&self, v: &Name) -> bool {
        matches_bytes(self, v)
    }
}
impl PartialEq<Name> for &[u8] {
    fn eq(&self, v: &Name) -> bool {
        matches_bytes(*self, v)
    }
}

pub fn check(text: &str, other: &str) {
    let n = Name(text.as_bytes().to_vec());
    let b = other.as_bytes();
    let expected = text == other;
    let direct = n == *other;
    let view = n == other;
    let reverse = *other == n;
    let back = other == n;
    let borrowed = &n == other;
    let inverse = other == &n;
    let bytes = n == *b;
    let shared = n == b;
    let from_slice = *b == n;
    let from_ref = b == n;
    let by_ref = b == &n;
    let neq = n != *other;
    assert_eq!(direct, expected);
    assert_eq!(view, expected);
    assert_eq!(reverse, expected);
    assert_eq!(back, expected);
    assert_eq!(borrowed, expected);
    assert_eq!(inverse, expected);
    assert_eq!(bytes, expected);
    assert_eq!(shared, expected);
    assert_eq!(from_slice, expected);
    assert_eq!(from_ref, expected);
    assert_eq!(by_ref, expected);
    assert_eq!(neq, !expected);
}

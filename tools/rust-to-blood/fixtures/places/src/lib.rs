//! Where one slice begins in another.

/// What follows a header, if there is one.
fn unwrapped(data: &[u8]) -> &[u8] {
    if data.starts_with(b"wrap") { &data[6..data.len() - 1] } else { data }
}

fn begins(data: &[u8]) -> usize {
    let inner = unwrapped(data);
    let base = inner.as_ptr() as usize - data.as_ptr() as usize;
    base + inner.len()
}

#[test]
fn inside() {
    assert_eq!(begins(b"wrap__abcd_"), 10);
    assert_eq!(begins(b"abcd"), 4);
    assert_eq!(begins(b""), 0);
    let data: Vec<u8> = (0..100).collect();
    assert_eq!(begins(&data[3..]), 97);
}

struct Tables<'a> {
    names: &'a [u8],
    rest: &'a [u8],
}

fn tables(data: &[u8]) -> Option<Tables<'_>> {
    let (names, rest) = data.split_at_checked(usize::from(*data.first()?))?;
    Some(Tables { names, rest })
}

fn rest_at(data: &[u8]) -> Option<usize> {
    let tables = tables(data)?;
    let at = (tables.rest.as_ptr() as usize).checked_sub(data.as_ptr() as usize)?;
    (at == tables.names.len()).then_some(at + tables.rest.len())
}

#[test]
fn in_a_struct() {
    assert_eq!(rest_at(&[2, 0, 7, 7]), Some(4));
    // An empty slice has a place too.
    assert_eq!(rest_at(&[3, 0, 7]), Some(3));
    assert_eq!(rest_at(&[4, 0, 7]), None);
    assert_eq!(rest_at(&[]), None);
}

#[test]
fn of_texts() {
    let line = String::from("  key = value ");
    let word = line.split('=').nth(1).unwrap().trim();
    assert_eq!((word, word.as_ptr().addr() - line.as_ptr().addr()), ("value", 8));
    let places: Vec<_> = line.split_whitespace().map(|w| w.as_ptr() as usize - line.as_ptr() as usize).collect();
    assert_eq!(places, [2, 6, 8]);
}

#[test]
fn compared() {
    let bytes = b"0123456789".to_vec();
    let part = &bytes[4..8];
    assert!(part.as_ptr() >= bytes.as_ptr() && !(part.as_ptr() <= bytes.as_ptr()));
    assert!(part.as_ptr() < bytes.as_ptr().wrapping_add(bytes.len()));
    assert!(part.as_ptr() > bytes.as_ptr().wrapping_add(3) && !(part.as_ptr() > bytes.as_ptr().wrapping_add(4)));
    assert_eq!(part[1..].as_ptr() as usize - bytes.as_ptr() as usize, 5);
}

struct Collector(Vec<u8>);

impl Collector {
    fn finish(self) -> Box<[u8]> {
        self.0.into()
    }
}

#[test]
fn asked_once() {
    let collector = Collector(vec![1, 2]);
    assert_eq!(collector.finish()[..], [1, 2]);
    assert_eq!(Collector(vec![1, 2, 3]).finish()[1..], [2, 3]);
}

fn alone(data: &[u8]) -> usize {
    data.as_ptr() as usize % 8
}

#[test]
fn an_address() {
    assert!(alone(b"ab") < 8);
}

/// Blood's `Cow` has a copy, which lies elsewhere.
#[test]
fn of_a_cow() {
    let bytes = b"abc";
    let part = std::borrow::Cow::Borrowed(&bytes[1..]);
    assert_eq!(part.as_ptr() as usize - bytes.as_ptr() as usize, 1);
}

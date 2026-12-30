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

#[cfg(test)]
mod tests;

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

struct Lists {
    here: Option<Vec<(u8, u32)>>,
    count: u32,
}

fn doubled(lists: &mut Lists) {
    lists.here.iter_mut().flatten().for_each(|entry| entry.1 *= 2);
    lists.count += 1;
}

#[test]
fn inside_an_option() {
    let mut lists = Lists { here: Some(vec![(1, 2), (3, 4)]), count: 0 };
    doubled(&mut lists);
    doubled(&mut lists);
    assert_eq!((lists.here, lists.count), (Some(vec![(1, 8), (3, 16)]), 2));
    let mut none = Lists { here: None, count: 0 };
    doubled(&mut none);
    assert_eq!((none.here, none.count), (None, 1));
}

struct Name(Vec<u8>, usize);

impl From<String> for Name {
    fn from(text: String) -> Self {
        Self(text.into_bytes(), 1)
    }
}

#[test]
fn made_arrays() {
    let mut names: Vec<Name> = Vec::new();
    names.extend(["-".repeat(3) + "*", "a".to_owned()].map(Name::from));
    let mut n = 0;
    let [first, second] = [String::from("x"), "yz".into()].map(|text| {
        n += 1;
        Name(text.into_bytes(), n)
    });
    names.extend([first, second]);
    let seen: Vec<_> = names.iter().map(|name| (&name.0[..], name.1)).collect();
    assert_eq!(seen, [(&b"---*"[..], 1), (b"a", 1), (b"x", 1), (b"yz", 2)]);
    assert_eq!([0u64, 1, 9, 10, 99, 100].map(u64::checked_ilog10), [None, Some(0), Some(0), Some(1), Some(1), Some(2)]);
}

type Slot = Option<(u8, u32)>;
type Filled<'a> = std::iter::FilterMap<std::slice::Iter<'a, Slot>, fn(&'a Slot) -> Option<(&'a u8, &'a u32)>>;

struct Slots(Vec<Slot>);

impl Slots {
    fn iter(&self) -> Filled<'_> {
        self.0.iter().filter_map(|slot| slot.as_ref().map(|(k, v)| (k, v)))
    }
}

#[test]
fn a_pointer_to_a_closure() {
    let slots = Slots(vec![Some((1, 10)), None, Some((2, 20))]);
    assert_eq!(slots.iter().map(|(k, v)| u32::from(*k) + v).sum::<u32>(), 33);
}

/// A `Cow` has a copy in Blood.
fn begins_at(name: &std::borrow::Cow<'_, [u8]>, line: &[u8]) -> usize {
    name.as_ptr() as usize - line.as_ptr() as usize
}

#[test]
fn a_borrowed_cow_lies_in_its_source() {
    let line = b"ab cd";
    assert_eq!(begins_at(&std::borrow::Cow::Borrowed(&line[3..]), line), 3);
}

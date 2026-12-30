//! Views moved along in what is lent, parts of values that hold views, and types that Blood wants said.

/// Moves what the caller holds.
fn number(rest: &mut &[u8]) -> Option<u32> {
    let mut value = 0;
    for shift in (0..35).step_by(7) {
        let (&byte, tail) = rest.split_first()?;
        *rest = tail;
        value |= u32::from(byte & 0x7f) << shift;
        if byte < 0x80 {
            return Some(value);
        }
    }
    None
}

fn pad(bytes: &mut Vec<u8>, limit: usize) -> Result<(), &'static str> {
    while !bytes.len().is_multiple_of(4) {
        bytes.push(0);
    }
    if bytes.len() > limit { Err("too long") } else { Ok(()) }
}

/// The error lives longer than what `pad` changes.
fn padded(bytes: &[u8], limit: usize) -> Result<Vec<u8>, &'static str> {
    let mut out = bytes.to_vec();
    pad(&mut out, limit)?;
    Ok(out)
}

struct Kept<'a> {
    names: Vec<&'a str>,
    at: Vec<usize>,
}

impl<'a> Kept<'a> {
    fn into_parts(self) -> (Vec<usize>, Vec<&'a str>) {
        (self.at, self.names)
    }
}

enum Slot<'a> {
    Stub(u64),
    Name(&'a [u8]),
}

impl Slot<'_> {
    fn end(self, at: u64) -> Option<u64> {
        let size = match self {
            Slot::Stub(size) => size,
            Slot::Name(name) => name.len() as u64 + 1,
        };
        at.checked_add(size)
    }
}

fn section(name: &[u8]) -> (&[u8], usize) {
    let shown: &[u8] = match name {
        b".plt" => b".iplt",
        b".got.plt" => b".igot.plt",
        _ => name,
    };
    (shown, shown.len())
}

/// The bytes between the first and the last two.
fn middle(tail: &[u8]) -> Option<&[u8]> {
    match tail {
        [b'h', name @ .., b'E', _] => Some(name),
        _ => None,
    }
}

struct Plan {
    size: u32,
}

struct Frames {
    plan: Option<Box<Plan>>,
}

#[derive(Clone, Copy, PartialEq)]
enum Kind {
    Code,
    Data,
}

struct Reader<'a>(&'a [u8]);

impl<'a> Reader<'a> {
    /// Points its own view further along.
    fn take(&mut self, count: usize) -> Option<&'a [u8]> {
        let (head, tail) = self.0.split_at_checked(count)?;
        self.0 = tail;
        Some(head)
    }

    fn pair(&mut self) -> Option<(u8, u8)> {
        let head = self.take(2)?;
        Some((head[0], head[1]))
    }
}

const WIDE: u8 = 4;

/// A list with a named constant, which leaves the function.
fn flags(wide: bool) -> &'static [u8] {
    match wide {
        true => &[0, WIDE],
        false => &[0],
    }
}

/// A closure with bare arms, asked where it is written out.
fn packed(text: &str) -> Option<u32> {
    let mut parts = text.split('.');
    let mut field = |max: u32| match parts.next() {
        None => Some(0),
        Some(part) => part.parse::<u32>().ok().filter(|&n| n <= max),
    };
    Some((field(9)? << 8) | field(5)?)
}

struct Entry {
    size: u32,
}

/// Pairs that own what the result has a view of.
fn largest(entries: &std::collections::BTreeMap<u32, Entry>) -> Vec<u32> {
    let mut ordered: Vec<(u32, &Entry)> = entries.iter().map(|(&k, e)| (k, e)).collect();
    ordered.sort_by(|a, b| b.1.size.cmp(&a.1.size));
    ordered.iter().map(|(k, _)| *k).collect()
}

/// A text that is only looked at, and one that ends in quotes.
fn quoted(word: &str) -> String {
    let shown = word.replace('\'', "+");
    format!("'{shown}'")
}

fn head(bytes: &[u8]) -> [u8; 2] {
    *bytes.first_chunk::<2>().unwrap()
}

fn count(lists: &[Option<Vec<u32>>]) -> Option<usize> {
    let list: &[u32] = lists.first()?.as_ref()?;
    Some(list.len())
}

/// The list leaves two loops at once, and is used after them.
fn until(rows: &[&[u32]], stop: u32) -> Vec<u32> {
    let mut out = Vec::new();
    for row in rows {
        for &x in *row {
            if x == stop {
                return out;
            }
            out.push(x);
        }
    }
    out.push(stop);
    out
}

fn backwards<'a>(to: &mut Vec<(usize, &'a str)>, mut names: Vec<&'a str>) {
    while let Some(name) = names.pop() {
        to.push((name.len(), name));
    }
}

/// Swaps through a function that the caller gives.
fn pairs(bytes: &mut [u8], mut swap: impl FnMut(&mut [u8], usize) -> bool) -> usize {
    let mut at = 0;
    while at + 1 < bytes.len() && swap(bytes, at) {
        at += 2;
    }
    at
}

fn twice(n: u32, f: impl Fn(u32) -> u32) -> u32 {
    f(n) + f(n / 2)
}

/// A near miss: Blood allows no closure that leads back to its function.
fn tree(n: u32) -> u32 {
    if n == 0 { 1 } else { twice(n - 1, |x| tree(x)) }
}

#[test]
fn round_again() {
    assert_eq!(tree(3), 6);
}

/// A near miss: `&[]` lives for ever, and Blood ties it to the function.
#[test]
fn none_kept() {
    struct Lists<'a> {
        all: Vec<&'a [u32]>,
    }
    impl Lists<'_> {
        fn none(&mut self) {
            self.all.push(&[]);
        }
    }
    let mut lists = Lists { all: vec![&[1]] };
    lists.none();
    assert_eq!(lists.all.len(), 2);
}

/// Counted parts. At an error the closure points its bytes at `&[]`, which it gives no one.
pub fn counted(mut bytes: &[u8]) -> impl Iterator<Item = Result<&[u8], usize>> {
    std::iter::from_fn(move || {
        let size = usize::from(*bytes.first()?);
        let Some(part) = bytes.get(1..1 + size) else {
            let left = bytes.len();
            bytes = &[];
            return Some(Err(left));
        };
        bytes = &bytes[1 + size..];
        Some(Ok(part))
    })
}

pub fn all_counted(bytes: &[u8]) -> Result<Vec<&[u8]>, usize> {
    counted(bytes).collect()
}

/// The names refer to parts of what `rest` was before it went on.
pub fn ends(mut rest: &[u8]) -> Vec<u8> {
    let mut out = Vec::new();
    while let [first, middle @ .., last] = rest {
        rest = middle;
        out.push(first ^ last);
        out.push(middle.len() as u8);
    }
    out
}

pub fn next_first<'a>(mut rest: &'a [&'a str]) -> Vec<&'a str> {
    let mut out = Vec::new();
    while let [first, tail @ ..] = rest {
        rest = tail;
        if let [next, ..] = rest {
            out.push(*next);
        }
        out.push(*first);
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn moved_along() {
        let mut rest = &[0x81, 1, 5, 0x80][..];
        assert_eq!(number(&mut rest), Some(129));
        assert_eq!(rest, [5, 0x80]);
        assert_eq!(number(&mut rest), Some(5));
        assert_eq!(number(&mut rest), None);
        assert!(rest.is_empty());
    }

    #[test]
    fn errors_outlive_what_is_changed() {
        assert_eq!(padded(b"abcde", 8), Ok(b"abcde\0\0\0".to_vec()));
        assert_eq!(padded(b"abcde", 4), Err("too long"));
    }

    #[test]
    fn taken_apart() {
        let kept = Kept { names: vec!["a", "b"], at: vec![3] };
        assert_eq!(kept.into_parts(), (vec![3], vec!["a", "b"]));
        assert_eq!(Slot::Stub(5).end(1), Some(6));
        assert_eq!(Slot::Name(b"ab").end(1), Some(4));
        assert_eq!(Slot::Stub(1).end(u64::MAX), None);
        assert_eq!(middle(b"habcE!"), Some(&b"abc"[..]));
        assert_eq!(middle(b"xabcE!"), None);
    }

    #[test]
    fn literals_of_different_lengths() {
        assert_eq!(section(b".plt"), (&b".iplt"[..], 5));
        assert_eq!(section(b".got.plt"), (&b".igot.plt"[..], 9));
        assert_eq!(section(b".text"), (&b".text"[..], 5));
    }

    #[test]
    fn boxed_parts() {
        let mut frames = Frames { plan: Some(Box::new(Plan { size: 7 })) };
        assert_eq!(frames.plan.as_deref().map(|plan| plan.size), Some(7));
        frames.plan = None;
        assert!(frames.plan.as_deref().is_none());
    }

    #[test]
    fn numbers_say_their_types() {
        let rank = |kind: Kind| match kind {
            Kind::Code => 0,
            Kind::Data => 1,
        };
        let mut kinds = vec![Kind::Data, Kind::Code];
        assert!(!kinds.is_sorted_by_key(|&kind| rank(kind)));
        kinds.sort_by_key(|&kind| rank(kind));
        assert!(kinds == [Kind::Code, Kind::Data]);
        assert_eq!((0x0102_i16).swap_bytes(), 0x0201);
        assert_eq!((0x0102_0304_i32).to_be(), 0x0403_0201);
        assert_eq!((-2_i64).swap_bytes(), -72_057_594_037_927_937);
    }

    #[test]
    fn lists_of_names() {
        let rows: Vec<Vec<&str>> = ["a b", "c d e"].iter().map(|line| line.split(' ').collect()).collect();
        let first: Vec<&str> = rows.iter().map(|row| row[0]).collect();
        assert_eq!(first, ["a", "c"]);
        let mut words: Vec<String> = rows.iter().flatten().map(|name| (*name).to_owned()).collect();
        words.retain(|word| word != "d");
        assert_eq!(words, ["a", "b", "c", "e"]);
    }

    #[test]
    fn readers() {
        let mut reader = Reader(b"abcde");
        let first = reader.take(1).unwrap();
        assert_eq!(reader.pair(), Some((b'b', b'c')));
        assert_eq!((first, reader.0), (&b"a"[..], &b"de"[..]));
        assert_eq!(reader.take(3), None);
        assert_eq!(reader.0.len(), 2);
    }

    #[test]
    fn lists() {
        assert_eq!(count(&[Some(vec![1, 2])]), Some(2));
        assert_eq!(count(&[None]), None);
        assert_eq!(until(&[&[1, 2], &[3]], 3), [1, 2]);
        assert_eq!(until(&[&[1, 2], &[3]], 4), [1, 2, 3, 4]);
        let mut to = vec![(0, "")];
        backwards(&mut to, vec!["a", "bc"]);
        assert_eq!(to, [(0, ""), (2, "bc"), (1, "a")]);
    }

    #[test]
    fn small_views() {
        assert_eq!((flags(true), flags(false)), (&[0, 4][..], &[0][..]));
        assert_eq!((packed("3.4"), packed("2"), packed("1.6")), (Some(0x304), Some(0x200), None));
        let entries = [(1, Entry { size: 5 }), (2, Entry { size: 9 })].into_iter().collect();
        assert_eq!(largest(&entries), [2, 1]);
    }

    #[test]
    fn copies() {
        assert_eq!(quoted("a'b"), "'a+b'");
        assert_eq!(head(&[1, 2, 3]), [1, 2]);
        let words: [u8; 4] = *[[1u8, 2], [3, 4]].as_flattened().first_chunk::<4>().unwrap();
        assert_eq!(words, [1, 2, 3, 4]);
    }

    #[test]
    fn given_functions() {
        let mut bytes = [1, 2, 3, 4, 0, 5];
        let at = pairs(&mut bytes, |bytes, at| {
            bytes.swap(at, at + 1);
            bytes[at + 1] != 0
        });
        assert_eq!((at, bytes), (4, [2, 1, 4, 3, 5, 0]));
        for long in [false, true] {
            let mut out = vec![9];
            out.extend_from_slice(if long { b"zR\0" } else { b"\0" });
            assert_eq!(out.len(), if long { 4 } else { 2 });
        }
    }

    #[test]
    fn counted_parts() {
        assert_eq!(all_counted(&[1, 5, 0, 2, 7, 8]), Ok(vec![&[5][..], &[], &[7, 8]]));
        assert_eq!(all_counted(&[1, 5, 3, 1]), Err(2));
        assert_eq!(counted(&[9]).count(), 1);
    }

    #[test]
    fn a_slice_that_goes_on() {
        assert_eq!(ends(&[1, 2, 3, 4, 5]), [4, 3, 6, 1]);
        assert_eq!(next_first(&["a", "b", "c"]), ["b", "a", "c", "b", "c"]);
    }
}

// Blood takes a changed or repeated text for a view of the item it was made from.
pub fn changed_names(names: &[&str]) -> Vec<String> {
    names.iter().map(|n| n.replace("a", "b")).chain(names.iter().map(|n| n.repeat(2))).collect()
}

#[test]
fn changes_names() {
    assert_eq!(changed_names(&["aba", "c"]), ["bbb", "c", "abaaba", "cc"]);
}

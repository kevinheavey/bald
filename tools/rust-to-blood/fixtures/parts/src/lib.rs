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
}

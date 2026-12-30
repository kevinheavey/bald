//! Views that are kept while what they came from goes on, and iterators that say how long they are.
use std::collections::HashMap;

struct Cursor<'a> {
    bytes: &'a [u8],
    at: usize,
}

impl Cursor<'_> {
    fn number(&mut self) -> Option<usize> {
        let byte = *self.bytes.get(self.at)?;
        self.at += 1;
        Some(byte.into())
    }
}

/// The last part of a list of parts, with a number of its own. It moves the cursor after it has the part.
fn last_part<'a>(cursor: &mut Cursor<'a>, parts: usize) -> Option<(usize, &'a [u8])> {
    let mut part = &[][..];
    for _ in 0..parts {
        let len = cursor.number()?;
        part = cursor.bytes.get(cursor.at..cursor.at + len)?;
        cursor.at += len;
    }
    Some((cursor.number()?, part))
}

/// Where each name was first, over lists that this owns.
fn firsts(places: &[u32], lists: Vec<(u32, Vec<&str>)>) -> (Vec<u32>, Vec<u32>) {
    let mut seen: HashMap<&str, u32> = HashMap::new();
    let mut found = Vec::new();
    let mut rounds = Vec::new();
    for (&place, (round, names)) in places.iter().zip(lists) {
        if round == 0 {
            continue;
        }
        for name in names {
            if let Some(&at) = seen.get(name) {
                found.push(at);
            } else {
                seen.insert(name, place);
            }
        }
        rounds.push(round);
    }
    (found, rounds)
}

/// Even numbers, `left` of them if that is right.
struct Evens<'a> {
    from: &'a [u32],
    left: usize,
    most: Option<usize>,
}

impl Iterator for Evens<'_> {
    type Item = u32;
    fn next(&mut self) -> Option<u32> {
        while let Some((&first, rest)) = self.from.split_first() {
            self.from = rest;
            if first % 2 == 0 {
                self.left -= 1;
                return Some(first);
            }
        }
        None
    }
    fn size_hint(&self) -> (usize, Option<usize>) {
        (self.left, self.most.map(|_| self.left))
    }
}
impl ExactSizeIterator for Evens<'_> {}

/// One that gives its length itself.
struct Down(usize);

impl Iterator for Down {
    type Item = usize;
    fn next(&mut self) -> Option<usize> {
        self.0 = self.0.checked_sub(1)?;
        Some(self.0)
    }
}
impl ExactSizeIterator for Down {
    fn len(&self) -> usize {
        self.0
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parts() {
        let bytes = [2, 7, 8, 1, 9, 5];
        assert_eq!(last_part(&mut Cursor { bytes: &bytes, at: 0 }, 2), Some((5, &[9][..])));
        assert_eq!(last_part(&mut Cursor { bytes: &bytes, at: 5 }, 0), Some((5, &[][..])));
        assert_eq!(last_part(&mut Cursor { bytes: &bytes, at: 0 }, 3), None);
    }

    #[test]
    fn names() {
        let lists = vec![(1, vec!["a", "b"]), (0, vec!["c"]), (2, vec!["b", "c", "a"]), (3, vec!["c"])];
        assert_eq!(firsts(&[10, 20, 30, 40], lists.clone()), (vec![10, 10, 30], vec![1, 2, 3]));
        assert_eq!(firsts(&[10, 20, 30], lists.clone()), (vec![10, 10], vec![1, 2]));
        assert_eq!(firsts(&[1, 2, 3, 4, 5], lists), (vec![1, 1, 3], vec![1, 2, 3]));
    }

    #[test]
    fn lengths() {
        let mut evens = Evens { from: &[1, 2, 3, 4, 6], left: 3, most: Some(0) };
        assert_eq!(evens.len(), 3);
        assert_eq!(evens.next(), Some(2));
        assert_eq!(evens.len(), 2);
        assert_eq!(evens.sum::<u32>(), 10);
        let mut down = Down(4);
        assert_eq!((down.len(), down.next(), down.len()), (4, Some(3), 3));
    }

    #[test]
    #[should_panic(expected = "assertion `left == right` failed\n  left: None\n right: Some(1)")]
    fn no_length() {
        Evens { from: &[2], left: 1, most: None }.len();
    }
}

struct Named {
    name: [u8; 16],
}

/// The names of the last and the first.
fn ends(all: &[Named]) -> Vec<&[u8]> {
    let mut found = Vec::new();
    let mut one = &all[all.len() - 1];
    let name = &one.name;
    one = &all[0];
    found.push(&name[..2]);
    let name = &one.name;
    found.push(&name[1..2]);
    found
}

#[test]
fn a_name_stays() {
    let all = [Named { name: [1; 16] }, Named { name: [2; 16] }];
    assert_eq!(ends(&all), [&[2, 2][..], &[1]]);
}

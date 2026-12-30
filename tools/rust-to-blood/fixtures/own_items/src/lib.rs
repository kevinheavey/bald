//! Iterators over items that have an `into_iter` of their own, and `Cell::take`.
use std::cell::Cell;

#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct Seen {
    place: bool,
    count: u32,
}

pub struct Facts(Vec<String>);

impl<'a> IntoIterator for &'a Facts {
    type Item = &'a String;
    type IntoIter = std::slice::Iter<'a, String>;
    fn into_iter(self) -> Self::IntoIter {
        self.0[1..].iter()
    }
}

impl IntoIterator for Facts {
    type Item = String;
    type IntoIter = std::vec::IntoIter<String>;
    fn into_iter(self) -> Self::IntoIter {
        self.0.into_iter()
    }
}

pub fn lengths(facts: Option<&Facts>) -> Vec<usize> {
    facts.into_iter().flatten().map(|f| f.len()).collect()
}

pub fn all(lists: Vec<Facts>) -> Vec<String> {
    lists.into_iter().flatten().collect()
}

pub fn numbers(all: bool, some: &[u32]) -> Vec<u32> {
    let all = all.then_some(0..some.len() as u32).into_iter().flatten();
    all.chain(some.iter().copied()).collect()
}

pub fn taken(seen: &Cell<Seen>, name: &Cell<Option<u8>>) -> (Seen, Option<u8>) {
    (seen.take(), name.take())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn facts(names: &[&str]) -> Facts {
        Facts(names.iter().map(|n| n.to_string()).collect())
    }

    #[test]
    fn its_own_items() {
        assert_eq!(lengths(Some(&facts(&["a", "bc", "def"]))), [2, 3]);
        assert_eq!(lengths(None), []);
        assert_eq!(all(vec![facts(&["a", "b"]), facts(&[]), facts(&["c"])]), ["a", "b", "c"]);
    }

    #[test]
    fn ranges() {
        assert_eq!(numbers(true, &[7, 8]), [0, 1, 7, 8]);
        assert_eq!(numbers(false, &[7, 8]), [7, 8]);
    }

    #[test]
    fn a_cell_is_left_with_the_default() {
        let (seen, name) = (Cell::new(Seen { place: true, count: 4 }), Cell::new(Some(3)));
        assert_eq!(taken(&seen, &name), (Seen { place: true, count: 4 }, Some(3)));
        assert_eq!(taken(&seen, &name), (Seen::default(), None));
    }
}

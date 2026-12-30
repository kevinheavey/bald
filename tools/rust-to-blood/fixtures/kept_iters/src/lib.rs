//! Iterators made of others, kept in variables and in structs.
use std::cell::Cell;
use std::collections::{HashMap, HashSet};
use std::sync::{Arc, OnceLock};

#[derive(Debug, PartialEq)]
pub struct Item {
    pub id: u32,
    pub name: String,
    pub weak: bool,
}
pub enum Line {
    One(Item),
    Many(Vec<Part>),
    Nothing,
}
pub enum Part {
    Item(Item),
    Gap(u32),
}

impl Part {
    fn item(&self) -> Option<&Item> {
        match self {
            Part::Item(item) => Some(item),
            Part::Gap(_) => None,
        }
    }
}

impl Line {
    pub fn items(&self) -> impl Iterator<Item = &Item> + Clone {
        let (top, body): (Option<&Item>, &[Part]) = match self {
            Line::One(item) => (Some(item), &[]),
            Line::Many(parts) => (None, parts),
            Line::Nothing => (None, &[]),
        };
        top.into_iter().chain(body.iter().filter_map(Part::item))
    }
}

pub fn items(lines: &[Line]) -> impl Iterator<Item = &Item> + Clone {
    lines.iter().flat_map(Line::items).filter(|item| item.id != 0)
}

/// Every strong item, and the first weak one of each name.
struct Chosen<'a, I> {
    items: I,
    ahead: I,
    all: I,
    seen: HashSet<&'a [u8]>,
    count: Option<usize>,
}

pub fn chosen<'a, I: Iterator<Item = &'a Item> + Clone>(items: I) -> impl Iterator<Item = &'a Item> {
    Chosen { ahead: items.clone(), all: items.clone(), items, seen: HashSet::new(), count: None }
}

impl<'a, I: Iterator<Item = &'a Item> + Clone> Iterator for Chosen<'a, I> {
    type Item = &'a Item;

    fn next(&mut self) -> Option<Self::Item> {
        loop {
            let item = self.items.next()?;
            if !item.weak {
                return Some(item);
            }
            if let (item, true) = self.next_weak() {
                if self.is_few() {
                    return Some(item);
                }
            }
        }
    }
}

impl<'a, I: Iterator<Item = &'a Item> + Clone> Chosen<'a, I> {
    fn next_weak(&mut self) -> (&'a Item, bool) {
        for item in self.ahead.by_ref() {
            let first = self.seen.insert(item.name.as_bytes());
            if item.weak {
                return (item, first);
            }
        }
        unreachable!("both see the same items")
    }

    fn is_few(&mut self) -> bool {
        *self.count.get_or_insert_with(|| self.all.clone().count()) < 7
    }
}

/// What two readers see that take turns.
pub fn turns(lines: &[Line]) -> Vec<(u32, u32)> {
    let mut one = items(lines);
    one.next();
    let mut two = one.clone();
    let mut out = Vec::new();
    while let (Some(a), Some(_)) = (one.next(), one.next()) {
        out.push((a.id, two.next().map_or(0, |b| b.id)));
    }
    out.extend(two.map(|b| (0, b.id)));
    out
}

pub fn letters(words: &[Vec<u8>]) -> (Option<u8>, Vec<u8>) {
    let mut all = words.iter().flat_map(|word| word.iter());
    let first = all.next().copied();
    all.next();
    (first, all.copied().collect())
}

/// Without the first of each list.
pub fn tails(words: &[Vec<u8>]) -> (Option<(usize, u8)>, Vec<(usize, u8)>) {
    let mut all = words.iter().filter(|w| !w.is_empty()).flat_map(|word| word[1..].iter().copied().enumerate());
    (all.next(), all.collect())
}

/// The translator refuses this function: each step would count again.
pub fn counted(words: &[Vec<u8>], made: &Cell<u32>) -> Option<u8> {
    let mut all = words.iter().flat_map(|word| {
        made.set(made.get() + 1);
        word.iter()
    });
    all.next();
    all.next().copied()
}

/// A list, and the greatest of its numbers, which is found when it is first asked for.
pub struct Sizes {
    pub list: Vec<u32>,
    pub greatest: OnceLock<u32>,
    pub names: OnceLock<Arc<HashSet<u32>>>,
}

impl Sizes {
    pub fn greatest(&self) -> u32 {
        if self.greatest.get().is_none() {
            let _ = self.greatest.set(self.list.iter().copied().max().unwrap_or(0));
        }
        *self.greatest.wait()
    }

    pub fn holds(&self, n: u32) -> bool {
        let names = {
            if self.names.get().is_none() {
                let _ = self.names.set(Arc::new(self.list.iter().copied().collect()));
            }
            Arc::clone(self.names.wait())
        };
        names.contains(&n)
    }
}

pub fn end_with(list: &mut Vec<Item>, name: &str) {
    list.iter_mut().last().unwrap().name = name.into();
}

/// Forget the names that `words` has too, if they are long.
pub fn forget<'a>(known: &mut HashMap<&'a [u8], Option<u32>>, words: &[&'a [u8]]) -> usize {
    let mut looked = 0;
    for word in words {
        looked += 1;
        if (word.len() > 2 || word.first() == Some(&b'x'))
            && let Some(entry) = known.get_mut(word)
            && entry.is_some()
        {
            *entry = None;
            looked += 10;
        }
    }
    looked
}

#[cfg(test)]
mod tests {
    use super::*;

    fn item(id: u32, name: &str, weak: bool) -> Item {
        Item { id, name: name.to_owned(), weak }
    }

    fn lines() -> Vec<Line> {
        let many = vec![Part::Gap(7), Part::Item(item(2, "b", false)), Part::Item(item(3, "a", true)), Part::Gap(1)];
        let more = vec![Part::Item(item(0, "z", true)), Part::Item(item(5, "c", true)), Part::Item(item(6, "c", true))];
        vec![Line::One(item(1, "a", false)), Line::Nothing, Line::Many(many), Line::Many(Vec::new()), Line::Many(more)]
    }

    #[test]
    fn the_first_weak_one_of_a_name() {
        assert_eq!(items(&lines()).map(|i| i.id).collect::<Vec<_>>(), [1, 2, 3, 5, 6]);
        assert_eq!(chosen(items(&lines())).map(|i| i.id).collect::<Vec<_>>(), [1, 2, 5]);
        assert_eq!(chosen(items(&[])).count(), 0);
    }

    #[test]
    fn many_have_no_weak_ones() {
        let mut all = lines();
        all.extend([Line::One(item(8, "d", true)), Line::One(item(9, "e", false))]);
        assert_eq!(chosen(items(&all)).map(|i| i.id).collect::<Vec<_>>(), [1, 2, 9]);
    }

    #[test]
    fn a_list_of_items() {
        let list = [item(1, "a", true), item(2, "a", true), item(3, "b", true)];
        assert_eq!(chosen(list.iter()).map(|i| i.id).collect::<Vec<_>>(), [1, 3]);
    }

    #[test]
    fn readers_have_places_of_their_own() {
        assert_eq!(turns(&lines()), [(2, 2), (5, 3), (0, 5), (0, 6)]);
        assert_eq!(turns(&[]), []);
    }

    #[test]
    fn inner_lists_can_be_empty() {
        assert_eq!(letters(&[vec![], vec![1], vec![], vec![2, 3], vec![4]]), (Some(1), vec![3, 4]));
        assert_eq!(letters(&[]), (None, vec![]));
    }

    #[test]
    fn a_copy_looks_again() {
        let looks = Cell::new(0);
        let list = [item(1, "a", true), item(2, "a", true), item(3, "b", true)];
        let seen = list.iter().inspect(|_| looks.set(looks.get() + 1));
        assert_eq!(chosen(seen).count(), 2);
        assert_eq!(looks.get(), 9);
    }

    #[test]
    fn a_value_that_was_set_is_waited_for() {
        let sizes = Sizes { list: vec![3, 9, 4], greatest: OnceLock::new(), names: OnceLock::new() };
        assert_eq!((sizes.greatest(), sizes.greatest()), (9, 9));
        assert_eq!((sizes.holds(4), sizes.holds(5)), (true, false));
    }

    #[test]
    fn the_last_item_changes() {
        let mut list = vec![item(1, "a", true), item(2, "b", true)];
        end_with(&mut list, "end");
        assert_eq!((list[0].name.as_str(), list[1].name.as_str()), ("a", "end"));
    }

    #[test]
    #[should_panic]
    fn no_last_item() {
        end_with(&mut Vec::new(), "end");
    }

    #[test]
    fn long_names_are_forgotten() {
        let list: [(&[u8], u32); 4] = [(b"long", 1), (b"ab", 2), (b"x", 3), (b"other", 4)];
        let mut known: HashMap<_, _> = list.into_iter().map(|(name, n)| (name, Some(n))).collect();
        assert_eq!(forget(&mut known, &[b"long", b"ab", b"x", b"none", b"long"]), 25);
        assert_eq!(list.map(|(name, _)| known[name]), [None, Some(2), None, Some(4)]);
        assert_eq!(known.len(), 4);
    }

    #[test]
    fn a_part_of_each_list() {
        assert_eq!(
            tails(&[vec![9], vec![], vec![1, 2, 3, 4], vec![5, 6]]),
            (Some((0, 2)), vec![(1, 3), (2, 4), (0, 6)])
        );
    }
}

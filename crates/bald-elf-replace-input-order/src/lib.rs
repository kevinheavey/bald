//! Which of two objects comes first in the link.
use bald_elf_replace_inputs::Shelf;
use rustc_hash::FxHashMap;
use std::cell::RefCell;

/// The order of the link's objects.
pub struct Order<'a, 'l, 'c, 'link> {
    pub par: &'a bald_par::Par,
    pub shelf: &'a Shelf<'l, 'c, 'link>,
    /// The places the full link recorded, each read once: that decodes all
    /// an object's record.
    recorded: RefCell<FxHashMap<String, Option<u64>>>,
}
impl<'a, 'l, 'c, 'link> Order<'a, 'l, 'c, 'link> {
    pub fn new(par: &'a bald_par::Par, shelf: &'a Shelf<'l, 'c, 'link>) -> Self {
        Self { par, shelf, recorded: RefCell::default() }
    }

    /// Whether the object with key `a` comes before the one with key `b` in
    /// the link's order: the command line's, or where either has no place
    /// there (an archive's member), the order the full link recorded.
    pub fn before(&self, a: &str, b: &str) -> Option<bool> {
        if let Some((a, b)) = self.shelf.order.get(a).zip(self.shelf.order.get(b)) {
            return Some(a < b);
        }
        self.recorded(a).zip(self.recorded(b)).map(|(a, b)| a < b)
    }

    fn recorded(&self, key: &str) -> Option<u64> {
        if let Some(&place) = self.recorded.borrow().get(key) {
            return place;
        }
        let place = bald_elf_replace_old::order(self.par, self.shelf.loaded, key);
        self.recorded.borrow_mut().insert(key.to_owned(), place);
        place
    }
}

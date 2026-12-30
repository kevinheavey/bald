//! `RefCell`s that change through a shared reference, or that an `Rc` shares.
use std::cell::{Cell, RefCell};
use std::collections::HashMap;
use std::rc::Rc;

/// A table of answers that a method with `&self` fills.
#[derive(Default)]
pub struct Memo {
    known: RefCell<HashMap<u64, u64>>,
    order: RefCell<Vec<u64>>,
    asked: Cell<u64>,
    last: RefCell<Option<String>>,
}
impl Memo {
    pub fn collatz(&self, n: u64) -> u64 {
        self.asked.set(self.asked.get() + 1);
        if n <= 1 {
            return 0;
        }
        if let Some(&steps) = self.known.borrow().get(&n) {
            return steps;
        }
        let steps = 1 + self.collatz(if n % 2 == 0 { n / 2 } else { 3 * n + 1 });
        self.known.borrow_mut().insert(n, steps);
        self.order.borrow_mut().push(n);
        steps
    }
    pub fn count(&self) -> usize {
        self.known.borrow().len()
    }
    pub fn note(&self, text: &str) -> Option<String> {
        let old = self.last.replace(Some(text.to_owned()));
        if old.is_none() && self.order.borrow().is_empty() {
            self.order.borrow_mut().push(1);
        }
        old
    }
    pub fn sorted(&self) -> Vec<u64> {
        let mut order = self.order.borrow_mut();
        order.sort_unstable();
        order.dedup();
        order.clone()
    }
    pub fn sum(&self) -> u64 {
        let mut sum = 0;
        for n in self.order.borrow().iter() {
            if *n > 100 {
                break;
            }
            sum += n;
        }
        self.order.borrow_mut().clear();
        sum
    }
    pub fn forget(&self) -> Option<String> {
        self.known.take();
        self.last.borrow_mut().take()
    }
    pub fn first_above(&self, n: u64) -> Option<u64> {
        let order = self.order.borrow();
        for x in order.iter() {
            if *x > n {
                return Some(*x);
            }
        }
        None
    }
}

/// Two owners of one list, of which one changes it.
pub struct State {
    pub dirs: Option<Rc<RefCell<Vec<String>>>>,
    pub count: usize,
}
impl State {
    pub fn add(&mut self, dir: &str) {
        if let Some(dirs) = &self.dirs {
            dirs.borrow_mut().push(dir.to_owned());
        }
        self.count += 1;
    }
}
pub fn known(found: Option<&RefCell<Vec<String>>>) -> usize {
    let known = found.map_or(0, |found| found.borrow().len());
    if let Some(found) = found
        && known > 3
    {
        found.borrow_mut().truncate(1);
    }
    known
}
pub fn shared(names: &[&str]) -> (usize, usize, Vec<String>) {
    let dirs = Rc::new(RefCell::new(Vec::new()));
    let mut state = State { dirs: Some(dirs.clone()), count: 0 };
    for name in names {
        state.add(name);
    }
    let seen = known(state.dirs.as_deref());
    let own = dirs.borrow().clone();
    (state.count, seen, own)
}
/// What is behind a reference in another value.
pub struct Walk<'a> {
    pub warnings: Option<&'a RefCell<Vec<String>>>,
}
impl Walk<'_> {
    pub fn warn(&self, text: &str) -> bool {
        let Some(warnings) = self.warnings else { return false };
        if warnings.borrow().iter().any(|w| w == text) {
            return false;
        }
        warnings.borrow_mut().push(text.to_owned());
        true
    }
}
/// Rust allows two of these at once, which Blood's box doesn't.
pub fn nested(memo: &Memo) -> usize {
    let order = memo.order.borrow();
    order.len() + length(memo)
}
fn length(memo: &Memo) -> usize {
    memo.order.borrow().len()
}
/// The condition's borrow is over in the `else`.
pub fn otherwise(memo: &Memo) -> u64 {
    if let Some(n) = memo.order.borrow().first() {
        *n
    } else {
        memo.order.borrow_mut().push(7);
        0
    }
}
/// The second borrow ends the program.
pub fn twice(memo: &Memo) -> usize {
    let mut order = memo.order.borrow_mut();
    order.push(1);
    memo.order.borrow_mut().push(2);
    order.len()
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn memo() {
        let memo = Memo::default();
        assert_eq!(memo.collatz(6), 8);
        assert_eq!(memo.asked.get(), 9);
        assert_eq!(memo.collatz(6), 8);
        assert_eq!((memo.asked.get(), memo.count()), (10, 8));
        assert_eq!(memo.first_above(9), Some(16));
        assert_eq!(memo.first_above(90), None);
        assert_eq!(memo.sorted(), [2, 3, 4, 5, 6, 8, 10, 16]);
        assert_eq!(memo.sum(), 54);
        assert_eq!(memo.sum(), 0);
        assert_eq!(memo.note("a"), None);
        assert_eq!(memo.note("b").as_deref(), Some("a"));
        assert_eq!(memo.sum(), 1);
        assert_eq!(memo.forget().as_deref(), Some("b"));
        assert_eq!((memo.forget(), memo.count()), (None, 0));
    }
    #[test]
    fn owners() {
        assert_eq!(shared(&["a", "b"]), (2, 2, vec!["a".to_owned(), "b".to_owned()]));
        assert_eq!(shared(&["a", "b", "c", "d"]), (4, 4, vec!["a".to_owned()]));
        assert_eq!(shared(&[]), (0, 0, vec![]));
    }
    #[test]
    fn warnings() {
        let warnings = RefCell::new(Vec::new());
        let walk = Walk { warnings: Some(&warnings) };
        assert!(walk.warn("a") && !walk.warn("a") && walk.warn("b"));
        assert!(!Walk { warnings: None }.warn("a"));
        assert_eq!(warnings.into_inner(), ["a", "b"]);
    }
    #[test]
    fn both() {
        assert_eq!(nested(&Memo::default()), 0);
    }
    #[test]
    fn orders() {
        let memo = Memo::default();
        assert_eq!((otherwise(&memo), otherwise(&memo)), (0, 7));
    }
    #[test]
    #[should_panic(expected = "already borrowed")]
    fn borrowed_twice() {
        twice(&Memo::default());
    }
}

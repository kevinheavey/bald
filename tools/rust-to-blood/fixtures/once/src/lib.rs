//! Cells that are filled once with values that Blood's own cells don't take.
use std::cell::{Cell, OnceCell};
use std::collections::HashMap;
use std::sync::{Arc, OnceLock};

#[derive(Debug, PartialEq, Eq)]
pub struct Index {
    names: HashMap<Vec<u8>, usize>,
    order: Vec<Vec<u8>>,
}

pub struct Symbols {
    names: Vec<Vec<u8>>,
    index: OnceLock<Index>,
    flags: OnceCell<Vec<bool>>,
    maybe: OnceLock<Option<Vec<u32>>>,
    runs: Cell<u32>,
}

impl Symbols {
    pub fn new(names: &[&str]) -> Self {
        Symbols {
            names: names.iter().map(|n| n.as_bytes().to_vec()).collect(),
            index: OnceLock::new(),
            flags: OnceCell::new(),
            maybe: OnceLock::new(),
            runs: Cell::new(0),
        }
    }

    /// Written out where it is called.
    pub fn index(&self) -> &Index {
        self.index.get_or_init(|| {
            self.runs.set(self.runs.get() + 1);
            let mut names = HashMap::new();
            for (at, name) in self.names.iter().enumerate() {
                names.insert(name.clone(), at);
            }
            Index { names, order: self.names.clone() }
        })
    }

    pub fn find(&self, name: &[u8]) -> Option<usize> {
        self.index().names.get(name).copied()
    }

    /// A reference to a part of the value, by two ways out.
    pub fn longest(&self, least: usize) -> Option<&Vec<u8>> {
        let index = self.index();
        for name in &index.order {
            if name.len() >= least {
                return Some(name);
            }
        }
        index.order.last().filter(|name| name.len() + 1 >= least)
    }

    pub fn flags(&self) -> &[bool] {
        let flags = self.flags.get_or_init(|| self.names.iter().map(|n| n.len() > 1).collect());
        &flags[..]
    }

    pub fn maybe(&self) -> Option<&Vec<u32>> {
        self.maybe.get_or_init(|| (self.names.len() > 1).then(|| vec![7, 8, 9])).as_ref()
    }

    /// Both at once: they hold different types.
    pub fn both(&self) -> usize {
        let index = self.index();
        let flags = self.flags();
        index.order.iter().zip(flags).filter(|(_, long)| **long).map(|(name, _)| name.len()).sum()
    }

    /// The same cell twice at once.
    pub fn twice(&self) -> usize {
        let first = self.index();
        let second = self.index();
        first.order.len() * 10 + second.names.len()
    }

    /// It is put back before `find` looks at it again.
    pub fn again(&self) -> usize {
        let count = self.index().order.len();
        let mut total = 0;
        for i in 0..count {
            let name = self.index().order[i].clone();
            total += self.find(&name).unwrap() * 3;
        }
        total
    }

    /// `find` would look into the cell while it is lent.
    pub fn nested(&self) -> usize {
        self.index().order.iter().filter_map(|name| self.find(name)).sum()
    }
}

pub struct Slots {
    slots: Vec<OnceLock<Vec<u64>>>,
}

impl Slots {
    /// The first slot with at least so many, each of which is filled when it is looked at.
    pub fn first(&self, least: usize) -> Option<&Vec<u64>> {
        for (i, slot) in self.slots.iter().enumerate() {
            let list = slot.get_or_init(|| vec![i as u64; i]);
            if list.len() >= least {
                return Some(list);
            }
        }
        None
    }

    pub fn filled(&self) -> usize {
        self.slots.iter().filter(|slot| slot.get().is_some()).count()
    }

    /// Two that could be the same one.
    pub fn pair(&self, a: usize, b: usize) -> usize {
        let one = self.slots[a].get_or_init(Vec::new);
        let two = self.slots[b].get_or_init(Vec::new);
        one.len() + two.len()
    }
}

/// The variable refers to another cell while the first value is lent.
pub fn moved_on(a: &Symbols, b: &Symbols) -> usize {
    let mut at = a;
    let count = at.index().order.len();
    at = b;
    count * 10 + at.index().order.len()
}

/// Looks into the cell in a closure that Blood's `sort` runs.
pub fn sorted(s: &Symbols, mut names: Vec<Vec<u8>>) -> Vec<Vec<u8>> {
    names.sort_by_key(|name| s.index().names.get(name).copied());
    names
}

fn with_index(s: &Symbols, f: impl Fn(&[u8]) -> usize) -> usize {
    s.index().order.iter().map(|name| f(name)).sum()
}

/// The closure looks into the cell that is lent meanwhile.
pub fn by_closure(s: &Symbols) -> usize {
    with_index(s, |name| s.find(name).unwrap())
}

pub fn compared(a: &OnceLock<Vec<u8>>, b: &OnceLock<Vec<u8>>) -> bool {
    a == b
}

pub fn shown(a: &OnceLock<Vec<u8>>) -> String {
    format!("{a:?}")
}

pub fn copied(a: &OnceLock<Vec<u8>>) -> OnceLock<Vec<u8>> {
    a.clone()
}

/// `?`, `break` and `continue` while the value is lent.
pub fn sum_until(all: &[Symbols], stop: &[u8]) -> Option<usize> {
    let mut sum = 0;
    'all: for symbols in all {
        let index = symbols.index();
        let first = index.order.first()?;
        for name in &index.order {
            if name.is_empty() {
                continue 'all;
            }
            if name == stop {
                break 'all;
            }
            sum += name.len() * first.len();
        }
    }
    Some(sum)
}

/// The cell belongs to the thread that made it.
pub fn on_a_thread(cell: &OnceLock<Vec<u8>>) -> usize {
    let list = cell.get_or_init(|| vec![1]);
    let work = || cell.get().map_or(0, |list| list.len());
    let there: std::io::Result<usize> = std::thread::scope(|scope| {
        let handle = std::thread::Builder::new().stack_size(1 << 20).spawn_scoped(scope, work)?;
        Ok(handle.join().unwrap_or_else(|panic| std::panic::resume_unwind(panic)))
    });
    list.len() + there.unwrap()
}

pub fn changed(cell: &mut OnceLock<Vec<u8>>) {
    if let Some(list) = cell.get_mut() {
        list.push(1);
    }
}

/// Holds a cell in what a cell holds.
pub struct Outer {
    inner: OnceLock<Vec<u8>>,
    text: String,
}

pub fn chained(cell: &OnceLock<Outer>, short: bool) -> usize {
    let outer = cell.get_or_init(|| Outer { inner: OnceLock::new(), text: "outer".into() });
    let inner = outer.inner.get_or_init(|| outer.text.bytes().rev().collect());
    if short {
        return usize::from(inner[0]);
    }
    inner.len() + outer.text.len()
}

pub fn peek(cell: &OnceLock<Vec<u8>>) -> usize {
    if let Some(list) = cell.get() {
        return list.len();
    }
    match cell.get() {
        Some(list) => list.len() * 100,
        None => 1000,
    }
}

pub fn borrowed<'a>(cell: &OnceLock<Vec<&'a [u8]>>, of: &'a [u8]) -> usize {
    cell.get_or_init(|| vec![of]).len()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_copy_is_a_cell_of_its_own() {
        let (one, empty) = (OnceLock::new(), OnceLock::new());
        one.set(vec![1u8]).unwrap();
        let (two, other) = (copied(&one), copied(&empty));
        assert_eq!(two.get().map(|v| v.len()), Some(1));
        assert_eq!(one.get().map(|v| v[0]), Some(1));
        other.set(vec![2, 3]).unwrap();
        assert!(empty.get().is_none());
    }
    #[test]
    fn made_once_and_only_if_it_is_read() {
        let s = Symbols::new(&["a", "bcd", "ef"]);
        assert_eq!(s.runs.get(), 0);
        assert_eq!(s.find(b"ef"), Some(2));
        assert_eq!(s.find(b"x"), None);
        assert_eq!(s.find(b"a"), Some(0));
        assert_eq!(s.runs.get(), 1);
    }

    #[test]
    fn a_reference_leaves_by_each_way_out() {
        let s = Symbols::new(&["a", "bcd", "ef"]);
        assert_eq!(s.longest(1).unwrap(), b"a");
        assert_eq!(s.longest(2).map(|n| n.len()), Some(3));
        assert_eq!(s.longest(4), None);
        assert_eq!(s.longest(3).map(|n| n[1]), Some(b'c'));
        assert_eq!(Symbols::new(&["a", "b"]).longest(2).unwrap(), b"b");
        assert_eq!(s.runs.get(), 1);
    }

    #[test]
    fn several_at_once() {
        let s = Symbols::new(&["a", "bcd", "ef"]);
        assert_eq!(s.both(), 5);
        assert_eq!(s.both(), 5);
        assert_eq!(s.twice(), 33);
        assert_eq!(s.again(), 9);
        assert_eq!(s.flags(), [false, true, true]);
        assert_eq!(s.runs.get(), 1);
    }

    #[test]
    fn other_cells_and_closures() {
        let (a, b) = (Symbols::new(&["a", "bcd", "ef"]), Symbols::new(&["x"]));
        assert_eq!(moved_on(&a, &b), 31);
        assert_eq!(sorted(&a, vec![b"ef".to_vec(), b"zz".to_vec(), b"a".to_vec()]), [&b"zz"[..], b"a", b"ef"]);
    }

    #[test]
    fn each_way_out_puts_it_back() {
        let all = [Symbols::new(&["ab", "c"]), Symbols::new(&["x", "", "y"]), Symbols::new(&["d", "stop", "e"])];
        for _ in 0..2 {
            assert_eq!(sum_until(&all, b"stop"), Some(8));
            assert_eq!(sum_until(&all[..1], b"c"), Some(4));
        }
        let none = [Symbols::new(&["a"]), Symbols::new(&[])];
        assert_eq!(sum_until(&none, b"-"), None);
        assert_eq!(sum_until(&none, b"-"), None);
        assert_eq!(all[0].find(b"c"), Some(1));
        assert_eq!(none[1].index().order.len(), 0);
        assert_eq!(all[2].runs.get(), 1);
    }

    #[test]
    fn a_moved_cell_keeps_its_value() {
        let (a, b) = (Symbols::new(&["a"]), Symbols::new(&["b", "c"]));
        assert_eq!((a.twice(), b.twice()), (11, 22));
        let list = vec![b, a];
        assert_eq!(list[0].longest(1).unwrap(), b"b");
        assert_eq!(list[1].longest(1).unwrap(), b"a");
        assert_eq!(list[0].runs.get() + list[1].runs.get(), 2);
    }

    #[test]
    fn a_value_that_is_an_option() {
        assert_eq!(Symbols::new(&["a", "b"]).maybe().map(|m| m[2]), Some(9));
        let s = Symbols::new(&["a"]);
        assert!(s.maybe().is_none());
        assert!(s.maybe.get().is_some());
    }

    #[test]
    fn each_of_a_list_is_filled_when_it_is_reached() {
        let s = Slots { slots: (0..5).map(|_| OnceLock::new()).collect() };
        assert_eq!(s.filled(), 0);
        assert_eq!(s.first(2).unwrap(), &[2, 2]);
        assert_eq!(s.filled(), 3);
        assert_eq!(s.first(9), None);
        assert_eq!(s.filled(), 5);
        assert_eq!(s.first(4).unwrap()[3], 4);
        assert_eq!(s.first(1).unwrap(), &[1]);
    }

    #[test]
    fn a_cell_in_a_cell() {
        let cell = OnceLock::new();
        assert_eq!(chained(&cell, false), 10);
        assert_eq!(chained(&cell, true), usize::from(b'r'));
        assert_eq!(chained(&cell, false), 10);
    }

    #[test]
    fn set_and_taken_out() {
        let mut cell = OnceLock::new();
        assert_eq!(peek(&cell), 1000);
        assert_eq!(cell.set(vec![1, 2]), Ok(()));
        assert_eq!(cell.set(vec![3]), Err(vec![3]));
        assert_eq!(peek(&cell), 2);
        assert_eq!(cell.take(), Some(vec![1, 2]));
        assert_eq!(cell.take(), None);
        assert_eq!(peek(&cell), 1000);
        assert_eq!(cell.set(vec![4]), Ok(()));
        assert_eq!(cell.into_inner(), Some(vec![4]));
        let made: OnceLock<Vec<u8>> = OnceLock::from(vec![5, 6, 7]);
        assert_eq!(peek(&made), 3);
        let shared: OnceLock<Option<Arc<[u8]>>> = OnceLock::default();
        assert_eq!(shared.get_or_init(|| Some(Arc::from(vec![1u8, 2]))).as_ref().map(|a| a.len()), Some(2));
    }

    struct Rows {
        rows: [OnceCell<Vec<u32>>; 2],
        counts: HashMap<u32, OnceCell<u32>>,
        name: u32,
    }

    impl Rows {
        fn row(&self, i: usize) -> Result<&Vec<u32>, u32> {
            if i > 1 {
                return Err(9);
            }
            Ok(self.rows[i].get_or_init(|| vec![i as u32; 3]))
        }
    }

    fn a_row_and_an_entry(all: &mut Rows, i: usize) -> Result<u32, u32> {
        let mut sum = all.row(i)?.len() as u32;
        sum += *all.counts.entry(1).or_default().get_or_init(|| 5);
        Ok(sum + all.name)
    }

    #[test]
    fn a_reference_out_of_a_function_and_an_entry() {
        let mut all = Rows { rows: [OnceCell::new(), OnceCell::new()], counts: HashMap::new(), name: 2 };
        assert_eq!(a_row_and_an_entry(&mut all, 1), Ok(10));
        assert_eq!(a_row_and_an_entry(&mut all, 2), Err(9));
        assert_eq!(all.rows[1].get(), Some(&vec![1, 1, 1]));
        assert!(all.rows[0].get().is_none());
    }

    #[test]
    fn a_function_that_could_panic() {
        let cell: OnceCell<Vec<u8>> = OnceCell::new();
        let fill = |n: usize| cell.get_or_init(|| if n > 2 { panic!("too many") } else { vec![0; n] }).len();
        assert_eq!(fill(2), 2);
        assert_eq!(fill(9), 2);
    }

    #[test]
    #[should_panic(expected = "too many")]
    fn a_panic_in_the_function() {
        let cell: OnceCell<Vec<u8>> = OnceCell::new();
        let n = cell.get().map_or(7, |v| v.len());
        cell.get_or_init(|| if n > 2 { panic!("too many") } else { vec![0; n] });
    }

    #[test]
    #[should_panic(expected = "reentrant init")]
    fn a_function_that_fills_the_cell_itself() {
        let cell: OnceCell<Vec<u8>> = OnceCell::new();
        cell.get_or_init(|| {
            cell.get_or_init(|| vec![1]);
            vec![2]
        });
    }
}

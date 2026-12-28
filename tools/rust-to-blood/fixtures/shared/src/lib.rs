//! Shared pointers, atomics, cells that are filled once, and views out of a reader.
use std::cell::{Cell, OnceCell};
use std::rc::Rc;
use std::sync::atomic::{AtomicBool, AtomicI8, AtomicU8, AtomicU32, AtomicU64, AtomicUsize, Ordering};
use std::sync::{Arc, OnceLock};

struct Pair {
    regular: AtomicU8,
    seen: AtomicBool,
}

impl Pair {
    fn state(&self) -> &AtomicU8 {
        &self.regular
    }
}

struct Lent<'a> {
    count: &'a AtomicU64,
    list: &'a [AtomicU64],
}

fn raise(target: &AtomicU8, value: u8) -> u8 {
    if value > target.load(Ordering::Relaxed) {
        target.store(value, Ordering::Relaxed);
    }
    target.load(Ordering::Acquire)
}

#[test]
fn atomics_through_places_and_views() {
    let pair = Pair { regular: AtomicU8::new(3), seen: AtomicBool::new(false) };
    assert_eq!(raise(&pair.regular, 7), 7);
    assert_eq!(raise(pair.state(), 5), 7);
    let state = pair.state();
    assert_eq!(state.swap(9, Ordering::AcqRel), 7);
    assert_eq!(pair.state().load(Ordering::SeqCst), 9);
    assert!(!pair.seen.swap(true, Ordering::Relaxed));
    assert!(pair.seen.fetch_and(false, Ordering::Relaxed));
    assert!(!pair.seen.load(Ordering::Relaxed));
    let list: Vec<AtomicU64> = (0..4).map(|_| AtomicU64::new(1)).collect();
    let count = AtomicU64::new(0);
    let lent = Lent { count: &count, list: &list };
    for (i, item) in lent.list.iter().enumerate() {
        item.fetch_add(i as u64, Ordering::Relaxed);
        lent.count.fetch_add(item.load(Ordering::Relaxed), Ordering::Relaxed);
    }
    assert_eq!(count.load(Ordering::Relaxed), 10);
    let maybe = list.get(2);
    assert_eq!(maybe.map(|a| a.load(Ordering::Relaxed)), Some(3));
    assert_eq!(list.into_iter().map(AtomicU64::into_inner).collect::<Vec<_>>(), [1, 2, 3, 4]);
}

#[test]
fn atomics_wrap_and_compare() {
    let small = AtomicI8::new(-3);
    assert_eq!(small.fetch_max(-5, Ordering::Relaxed), -3);
    assert_eq!(small.fetch_min(-5, Ordering::Relaxed), -3);
    assert_eq!(small.fetch_sub(127, Ordering::Relaxed), -5);
    assert_eq!(small.load(Ordering::Relaxed), 124);
    assert_eq!(small.fetch_add(10, Ordering::Relaxed), 124);
    assert_eq!(small.into_inner(), -122);
    let size = AtomicUsize::new(1);
    assert_eq!(size.fetch_sub(2, Ordering::Relaxed), 1);
    assert_eq!(size.fetch_or(1, Ordering::Relaxed), usize::MAX);
    assert_eq!(size.fetch_and(0xf0, Ordering::Relaxed), usize::MAX);
    assert_eq!(size.fetch_xor(0xff, Ordering::Relaxed), 0xf0);
    assert_eq!(size.fetch_nand(0x0c, Ordering::Relaxed), 0x0f);
    assert_eq!(size.compare_exchange(1, 2, Ordering::AcqRel, Ordering::Relaxed), Err(!0x0c));
    assert_eq!(size.compare_exchange(!0x0c, 2, Ordering::SeqCst, Ordering::SeqCst), Ok(!0x0c));
    assert_eq!(size.load(Ordering::Relaxed), 2);
    let order = AtomicU32::new(5);
    // The place is read before the value is computed, and the value before the change.
    order.store(order.fetch_add(1, Ordering::Relaxed) * 10, Ordering::Relaxed);
    assert_eq!((order.swap(1, Ordering::Relaxed), order.swap(2, Ordering::Relaxed)), (50, 1));
}

/// Its `Clone` is not run when a pointer to it is cloned.
#[derive(Debug, PartialEq, Eq)]
struct Plan {
    name: String,
    parts: Vec<u32>,
}

impl Clone for Plan {
    fn clone(&self) -> Self {
        Plan { name: "copied".into(), parts: Vec::new() }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct Holder {
    plan: Option<Arc<Plan>>,
    names: Rc<Vec<String>>,
}

#[derive(Clone, Debug, PartialEq)]
enum Tree {
    End,
    Node(u32, Rc<Tree>),
}

fn sum(tree: &Tree) -> u32 {
    match tree {
        Tree::End => 0,
        Tree::Node(n, rest) => n + sum(rest),
    }
}

fn length(plan: &Plan) -> usize {
    plan.parts.len()
}

#[test]
fn shared_values_keep_what_they_are() {
    let plan = Arc::new(Plan { name: "a".into(), parts: vec![1, 2] });
    let same = Arc::clone(&plan);
    let other = Arc::new(Plan { name: "a".into(), parts: vec![1, 2] });
    assert!(Arc::ptr_eq(&plan, &same));
    assert!(!Arc::ptr_eq(&plan, &other));
    assert_eq!(plan, other);
    assert_eq!(same.name, "a");
    assert_eq!(same.parts[1], 2);
    assert_eq!(length(&same), 2);
    let holder = Holder { plan: Some(plan), names: Rc::new(vec!["x".into()]) };
    let copy = holder.clone();
    drop(holder);
    assert!(copy.plan.as_ref().is_some_and(|p| Arc::ptr_eq(p, &same)));
    assert_eq!(copy.names.iter().map(|n| n.len()).sum::<usize>(), 1);
    assert_eq!(format!("{copy:?}"), "Holder { plan: Some(Plan { name: \"a\", parts: [1, 2] }), names: [\"x\"] }");
    let tree = Tree::Node(1, Rc::new(Tree::Node(2, Rc::new(Tree::End))));
    assert_eq!(sum(&tree), 3);
    assert_eq!(tree, tree.clone());
}

#[test]
fn shared_values_come_out() {
    let list = Arc::new(vec![(String::from("m"), 9u64)]);
    let kept = list.clone();
    let mut owned = Arc::unwrap_or_clone(list);
    owned.push(("n".into(), 1));
    assert_eq!(kept.len(), 1);
    assert_eq!(owned.len(), 2);
    let empty: Arc<Vec<u32>> = Arc::default();
    assert!(empty.is_empty());
    let number: Rc<u32> = Rc::from(4);
    assert_eq!(*number + 1, 5);
}

struct Lazy {
    facts: OnceLock<(u16, bool)>,
    count: OnceCell<usize>,
    calls: Cell<u32>,
}

impl Lazy {
    fn count(&self) -> usize {
        *self.count.get_or_init(|| {
            self.calls.set(self.calls.get() + 1);
            7
        })
    }
}

#[test]
fn cells_are_filled_once() {
    let mut lazy = Lazy { facts: OnceLock::new(), count: OnceCell::new(), calls: Cell::new(0) };
    assert_eq!(lazy.facts.get(), None);
    assert_eq!(lazy.facts.set((1, true)), Ok(()));
    assert_eq!(lazy.facts.set((2, false)), Err((2, false)));
    assert_eq!(lazy.facts.get(), Some(&(1, true)));
    assert_eq!(lazy.count() + lazy.count(), 14);
    assert_eq!(lazy.calls.get(), 1);
    assert_eq!(lazy.count.take(), Some(7));
    assert_eq!(lazy.count.get(), None);
    assert_eq!(lazy.count(), 7);
    assert_eq!(lazy.calls.into_inner(), 2);
    assert_eq!(lazy.facts.into_inner(), Some((1, true)));
}

#[test]
#[should_panic(expected = "reentrant init")]
fn a_cell_that_fills_itself() {
    let cell = OnceCell::new();
    cell.get_or_init(|| {
        let _ = cell.set(1u32);
        2
    });
}

struct Cursor<'a> {
    bytes: &'a [u8],
    position: usize,
}

impl<'a> Cursor<'a> {
    fn remaining(&self) -> &'a [u8] {
        &self.bytes[self.position..]
    }
    fn take(&mut self, n: usize) -> Option<&'a [u8]> {
        let taken = self.bytes.get(self.position..self.position + n)?;
        self.position += n;
        Some(taken)
    }
    fn skip(&mut self, n: usize) -> Option<()> {
        self.take(n).map(|_| ())
    }
}

struct Reader<'a> {
    cursor: Cursor<'a>,
    steps: u32,
}

impl<'a> Reader<'a> {
    fn skip(&mut self, n: usize) -> Result<(), u32> {
        self.steps += 1;
        self.cursor.skip(n).ok_or(self.steps)
    }
    /// The view is of the bytes, not of the reader that changes.
    fn name(&mut self) -> Result<&'a [u8], u32> {
        let rest = self.cursor.remaining();
        let len = rest.iter().position(|&b| b == 0).ok_or(99u32)?;
        self.skip(len + 1)?;
        Ok(&rest[..len])
    }
}

#[test]
fn views_out_of_a_reader() {
    let bytes = *b"ab\0c\0d";
    let mut reader = Reader { cursor: Cursor { bytes: &bytes, position: 0 }, steps: 0 };
    assert_eq!(reader.name(), Ok(&b"ab"[..]));
    assert_eq!(reader.name(), Ok(&b"c"[..]));
    assert_eq!(reader.name(), Err(99));
    assert_eq!(reader.skip(2), Err(3));
    assert_eq!(reader.cursor.position, 5);
}

/// The reader goes on, or a new one starts, while `name` is still needed.
fn first_after(bytes: &[u8], start_again: bool) -> Result<(usize, u8), u32> {
    let mut reader = Reader { cursor: Cursor { bytes, position: 0 }, steps: 0 };
    let (steps, name) = named(&mut reader)?;
    let rest = if start_again { Reader { cursor: Cursor { bytes, position: 0 }, steps } } else { reader };
    let first = rest.cursor.remaining().first().copied().ok_or(rest.steps)?;
    Ok((name.len(), first))
}

fn named<'a>(reader: &mut Reader<'a>) -> Result<(u32, &'a [u8]), u32> {
    let name = reader.name()?;
    Ok((reader.steps, name))
}

#[test]
fn a_reader_moves_while_its_view_stays() {
    assert_eq!(first_after(b"ab\0c", false), Ok((2, b'c')));
    assert_eq!(first_after(b"ab\0c", true), Ok((2, b'a')));
    assert_eq!(first_after(b"ab\0", false), Err(1));
    assert_eq!(first_after(b"ab", false), Err(99));
}

struct Rows {
    cells: Vec<Cell<u32>>,
    width: usize,
}

impl Rows {
    fn row(&self, i: usize) -> &[Cell<u32>] {
        &self.cells[i * self.width..(i + 1) * self.width]
    }
}

fn fill_once(cell: &Cell<u32>, value: u32) -> u32 {
    if cell.get() == 0 {
        cell.set(value);
    }
    cell.get()
}

#[test]
fn a_cell_of_a_returned_row() {
    let rows = Rows { cells: (0..4).map(|_| Cell::new(0)).collect(), width: 2 };
    assert_eq!(fill_once(&rows.row(1)[0], 5), 5);
    assert_eq!(fill_once(&rows.row(1)[0], 6), 5);
    assert_eq!(rows.cells[2].get(), 5);
    assert_eq!(rows.row(0)[1].get(), 0);
}

struct Job {
    body: Vec<u8>,
    sum: OnceLock<u64>,
    off: AtomicBool,
}

impl Job {
    fn sum(&self) -> u64 {
        *self.sum.get_or_init(|| self.body.iter().map(|&b| u64::from(b)).sum())
    }
}

struct Jobs(Vec<Arc<Job>>);

impl Jobs {
    fn total(&self) -> u64 {
        self.0.iter().filter(|j| !j.off.load(Ordering::Relaxed)).map(|j| j.sum()).sum()
    }
}

#[test]
fn one_owner_of_what_can_change() {
    let job = |n: u8| Arc::new(Job { body: vec![n; 3], sum: OnceLock::new(), off: AtomicBool::new(false) });
    let jobs = Jobs(vec![job(1), job(2), job(3)]);
    assert_eq!(jobs.0[1].sum.get(), None);
    assert_eq!(jobs.total(), 18);
    assert_eq!(jobs.0[1].sum.get(), Some(&6));
    jobs.0[1].off.store(true, Ordering::Relaxed);
    assert_eq!(jobs.total(), 12);
}

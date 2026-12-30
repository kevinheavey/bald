//! Locks whose value is lent to a closure, and what holds them.
use std::cell::Cell;
use std::collections::{BTreeMap, HashMap};
use std::sync::{Arc, Mutex, PoisonError};

#[derive(Default)]
pub struct Lock<T: ?Sized>(Mutex<T>);

impl<T> Lock<T> {
    pub const fn new(value: T) -> Self {
        Lock(Mutex::new(value))
    }

    pub fn into_inner(self) -> T {
        self.0.into_inner().unwrap_or_else(PoisonError::into_inner)
    }
}

impl<T: ?Sized> Lock<T> {
    pub fn with<R>(&self, f: impl FnOnce(&mut T) -> R + Send) -> R {
        let mut guard = self.0.lock().unwrap_or_else(PoisonError::into_inner);
        f(&mut guard)
    }
}

#[derive(Debug, Clone, PartialEq)]
enum Part {
    Moved { name: String, at: u64 },
    Kept,
}

type Diagnostics = Lock<Vec<String>>;

struct State {
    seen: BTreeMap<String, u32>,
    turns: u32,
}

struct Keeper<'a> {
    label: &'a str,
    state: Lock<State>,
    last: Lock<Option<Part>>,
    count: Lock<u64>,
}

impl<'a> Keeper<'a> {
    fn new(label: &'a str) -> Self {
        Keeper {
            label,
            state: Lock::new(State { seen: BTreeMap::new(), turns: 0 }),
            last: Lock::default(),
            count: Lock::new(7),
        }
    }

    fn see(&self, name: &str) -> u32 {
        self.state.with(|state| {
            state.turns += 1;
            let n = state.seen.entry(name.to_owned()).or_insert(0);
            *n += 1;
            *n
        })
    }

    fn turns(&self) -> u32 {
        self.state.with(|state| state.turns)
    }

    fn put(&self, part: Part) -> Option<Part> {
        self.last.with(|last| last.replace(part))
    }

    fn add(&self, more: u64) -> u64 {
        self.count.with(|count| {
            if more > 100 {
                return *count;
            }
            *count = count.wrapping_mul(3).wrapping_add(more);
            *count
        })
    }

    fn finish(self) -> (String, u64, Option<Part>) {
        (format!("{}{}", self.label, self.turns()), self.count.into_inner(), self.last.into_inner())
    }
}

fn warn(to: Option<&Diagnostics>, text: &str) -> bool {
    let Some(to) = to else { return false };
    to.with(|list| list.push(text.to_owned()));
    true
}

fn odd(list: &[u32], to: &Diagnostics) -> Result<u32, String> {
    let mut sum = 0;
    for &x in list {
        if x == 0 {
            return Err("none".into());
        }
        if x % 2 == 1 {
            to.with(|d| d.push(format!("{x} is odd")));
            continue;
        }
        sum += x;
    }
    Ok(sum)
}

#[test]
fn a_list_of_diagnostics() {
    let list = Diagnostics::new(Vec::new());
    assert!(warn(Some(&list), "one"));
    assert!(!warn(None, "two"));
    assert_eq!(odd(&[2, 3, 4, 5], &list), Ok(6));
    assert_eq!(odd(&[7, 0, 9], &list), Err("none".to_owned()));
    assert_eq!(list.into_inner(), ["one", "3 is odd", "5 is odd", "7 is odd"]);
}

#[test]
fn locks_in_a_struct() {
    let keeper = Keeper::new("k");
    assert_eq!((keeper.see("a"), keeper.see("b"), keeper.see("a")), (1, 1, 2));
    assert!(keeper.put(Part::Kept).is_none());
    let old = keeper.put(Part::Moved { name: "m".into(), at: 4 });
    assert!(matches!(old, Some(Part::Kept)));
    assert_eq!((keeper.add(2), keeper.add(101), keeper.add(1)), (23, 23, 70));
    let (label, count, last) = keeper.finish();
    assert_eq!((label.as_str(), count), ("k3", 70));
    assert!(matches!(last, Some(Part::Moved { name, at: 4 }) if name == "m"));
}

fn dropped(n: u32) -> Option<u32> {
    let lock = Lock::new(vec![n]);
    if n == 1 {
        return None;
    }
    for i in 0..n {
        let inner = Lock::new(String::from("x"));
        if i == 3 {
            break;
        }
        if i == 1 {
            continue;
        }
        let size = inner.with(|text| {
            text.push('y');
            text.len()
        });
        lock.with(|list| list.push(size as u32));
    }
    Some(lock.with(|list| list.iter().sum()))
}

#[test]
fn dropped_on_every_way_out() {
    assert_eq!((dropped(1), dropped(2), dropped(9)), (None, Some(4), Some(13)));
}

fn given(early: bool) -> Lock<u32> {
    let lock = Lock::new(5);
    if early {
        return lock;
    }
    lock.with(|n| *n += 1);
    lock
}

fn passed_on(n: &Lock<u32>, m: &Lock<u32>) -> u32 {
    n.with(|n| {
        *n += 1;
        m.with(|m| {
            *m += *n;
            *m
        }) + *n
    })
}

#[test]
fn one_inside_another() {
    let a = given(true);
    let b = given(false);
    assert_eq!(passed_on(&a, &b), 18);
    assert_eq!(passed_on(&b, &a), 32);
    assert_eq!((a.into_inner(), b.into_inner()), (19, 13));
}

#[test]
fn what_the_closure_takes_and_changes() {
    let lock = Lock::new(None);
    let text = String::from("moved in");
    let mut calls = 0;
    let first = lock.with(|slot| {
        calls += 1;
        *slot = Some(text);
        calls
    });
    let taken = lock.with(Option::take);
    let again = lock.with(Option::take);
    assert_eq!((first, calls, taken, again), (1, 1, Some("moved in".to_owned()), None));
}

#[test]
fn a_pair_under_one_lock() {
    let lock = Lock::new((vec![1u32], 0usize));
    let new = lock.with(|(list, opened)| {
        *opened += 1;
        list.push(9);
        (list.len(), *opened)
    });
    assert_eq!(new, (2, 1));
    let sizes = lock.with(|(list, _)| std::mem::take(list));
    assert_eq!(sizes, [1, 9]);
}

fn locked_here(lock: &Mutex<Vec<u32>>, x: u32) -> usize {
    let before = x as usize;
    let mut list = lock.lock().unwrap();
    for i in 0..x {
        if i == 2 {
            break;
        }
        list.push(i);
    }
    let size = list.len();
    size + before
}

fn only_changed(lock: &Mutex<Vec<u32>>) {
    let mut list = lock.lock().expect("not poisoned");
    if list.is_empty() {
        list.push(1);
    } else {
        list.clear();
    }
}

#[test]
fn a_guard_in_a_variable() {
    let lock = Mutex::new(Vec::new());
    assert_eq!((locked_here(&lock, 1), locked_here(&lock, 5)), (2, 8));
    only_changed(&lock);
    only_changed(&lock);
    assert_eq!(lock.into_inner().unwrap(), [1]);
}

#[test]
#[should_panic(expected = "in the lock")]
fn a_panic_under_a_lock() {
    let lock = Lock::new(1);
    lock.with(|n| {
        *n += 1;
        assert!(*n == 1, "in the lock");
    });
}

#[derive(Debug, Default)]
struct Shown {
    names: Mutex<Vec<String>>,
    n: Mutex<Option<u8>>,
}

pub struct Counted {
    n: Mutex<u32>,
    step: u32,
}

/// Nothing can own such a list in Blood, so no test calls this.
pub fn counted(all: &[Counted]) -> u32 {
    for (i, one) in all.iter().enumerate() {
        let mut n = one.n.lock().unwrap();
        *n += one.step + i as u32;
    }
    all.iter().map(|one| one.step).sum()
}

#[test]
fn shown() {
    let shown = Shown { names: Mutex::new(vec!["a".into()]), n: Mutex::default() };
    let text =
        "Shown { names: Mutex { data: [\"a\"], poisoned: false, .. }, n: Mutex { data: None, poisoned: false, .. } }";
    assert_eq!(format!("{shown:?}"), text);
    let text = "Mutex {\n    data: [\n        \"a\",\n    ],\n    poisoned: false,\n    ..\n}";
    assert_eq!(format!("{:#?}", shown.names), text);
}

fn shown_while_held(lock: &Mutex<u8>) -> String {
    let mut held = lock.lock().unwrap();
    *held += 1;
    format!("{lock:?}")
}

#[test]
fn shown_from_inside() {
    let lock = Mutex::new(1);
    assert_eq!(shown_while_held(&lock), "Mutex { data: \"<locked>\", poisoned: false, .. }");
    assert_eq!(format!("{lock:?}"), "Mutex { data: 2, poisoned: false, .. }");
}

fn seen<T: Copy>(m: &Mutex<T>) -> T {
    let g = m.lock().unwrap();
    *g
}

fn raise(m: &Mutex<u32>, by: u32) {
    let mut g = m.lock().unwrap();
    *g += by;
}

fn length(m: &Mutex<Vec<u32>>) -> usize {
    let g = m.lock().unwrap();
    g.len()
}

struct Guarded<'a> {
    log: &'a Cell<u32>,
    n: Mutex<u32>,
}

impl Drop for Guarded<'_> {
    fn drop(&mut self) {
        let n = seen(&self.n);
        self.log.set(self.log.get() * 10 + n);
    }
}

fn guarded(log: &Cell<u32>, early: bool) -> u32 {
    let a = Guarded { log, n: Mutex::new(1) };
    let b = Guarded { log, n: Mutex::new(2) };
    raise(&a.n, 3);
    if early {
        return 9;
    }
    drop(a);
    let n = seen(&b.n);
    n
}

#[test]
fn with_a_drop() {
    let log = Cell::new(0);
    assert_eq!((guarded(&log, false), log.get()), (2, 42));
    assert_eq!((guarded(&log, true), log.get()), (9, 4224));
}

struct Both {
    a: Mutex<Vec<u32>>,
    b: u32,
}

#[test]
fn assigned() {
    let mut p = Both { a: Mutex::new(vec![1]), b: 2 };
    p.a = Mutex::new(vec![4, 5]);
    p.b += length(&p.a) as u32;
    p = Both { a: Mutex::new(vec![7]), b: p.b + 1 };
    assert_eq!((p.b, p.a.into_inner().unwrap()), (5, vec![7]));
}

fn looped(n: u32) -> u32 {
    let mut sum = 0;
    for i in 0..n {
        let m = Mutex::new(i);
        if i == 1 {
            continue;
        }
        raise(&m, 1);
        if i == 4 {
            sum += m.into_inner().unwrap();
            break;
        }
        sum += seen(&m);
    }
    sum
}

#[test]
fn in_a_loop() {
    assert_eq!((looped(3), looped(9)), (4, 13));
}

#[test]
fn tuples() {
    let (m, k) = (Mutex::new(3u32), 4u32);
    raise(&m, k);
    let t = (Mutex::new(1u32), m);
    assert_eq!(seen(&t.1), 7);
    let (a, _) = t;
    assert_eq!(a.into_inner().unwrap(), 1);
}

fn moved_at_the_end(n: u32) -> u32 {
    let lock = Lock::new(n);
    if n > 3 { lock.into_inner() } else { lock.with(|n| *n + 1) }
}

#[test]
fn moved_last() {
    assert_eq!((moved_at_the_end(4), moved_at_the_end(2)), (4, 3));
}

struct Noted<'a>(&'a Cell<u32>, u32);

impl Drop for Noted<'_> {
    fn drop(&mut self) {
        self.0.set(self.0.get() * 10 + self.1);
    }
}

struct Side<'a> {
    first: Noted<'a>,
    n: Mutex<u32>,
    last: Noted<'a>,
}

fn side_by_side(log: &Cell<u32>, way: u32) -> u32 {
    let lock = Mutex::new(way);
    let _noted = Noted(log, 1);
    let side = Side { first: Noted(log, 2), n: Mutex::new(5), last: Noted(log, 3) };
    for i in 0..3 {
        let _each = Noted(log, 4);
        let inner = Mutex::new(i);
        raise(&inner, way);
        if seen(&inner) == 1 {
            continue;
        }
        if seen(&inner) == 4 {
            return seen(&side.n) + side.first.1;
        }
        if i == 2 {
            break;
        }
    }
    if way == 1 {
        return lock.into_inner().unwrap() + side.last.1;
    }
    drop(side);
    log.set(log.get() * 10);
    seen(&lock)
}

#[test]
fn beside_a_drop() {
    let run = |way| {
        let log = Cell::new(0);
        (side_by_side(&log, way), log.get())
    };
    assert_eq!(run(0), (0, 4442301));
    assert_eq!(run(1), (4, 444231));
    assert_eq!(run(2), (7, 444231));
    assert_eq!(run(4), (7, 4231));
}

fn a_reference_in_it(text: &str) -> usize {
    let lock = Mutex::new(vec![text]);
    lock.into_inner().unwrap().len()
}

fn a_guard_that_moves(lock: &Mutex<u32>) -> u32 {
    let mut guard = lock.lock().unwrap();
    *guard += 1;
    drop(guard);
    *lock.lock().unwrap()
}

#[test]
fn refused_reference() {
    assert_eq!(a_reference_in_it("a"), 1);
}

#[test]
fn refused_guard() {
    assert_eq!(a_guard_that_moves(&Mutex::new(1)), 2);
}

/// Owners of the same value in a table under a lock and outside of it.
#[derive(Debug, PartialEq)]
pub struct Name {
    pub bytes: Vec<u8>,
    pub at: Option<(usize, usize)>,
}
#[derive(Default)]
pub struct Names {
    table: Mutex<HashMap<(usize, usize), Arc<Name>>>,
}
impl Names {
    pub fn register(&self, key: (usize, usize), bytes: Vec<u8>) -> Arc<Name> {
        let value = Arc::new(Name { bytes, at: Some(key) });
        {
            let mut table = self.table.lock().unwrap();
            table.insert(key, value.clone());
        }
        value
    }
    pub fn get(&self, key: (usize, usize)) -> Option<Arc<Name>> {
        let table = self.table.lock().unwrap();
        table.get(&key).cloned()
    }
    pub fn release(&self, key: (usize, usize), value: &Arc<Name>) -> bool {
        let mut table = self.table.lock().unwrap();
        if table.get(&key).is_some_and(|v| Arc::ptr_eq(v, value)) {
            table.remove(&key);
            true
        } else {
            false
        }
    }
    /// The first value stays.
    pub fn made(&self, key: (usize, usize)) -> Arc<Name> {
        let mut table = self.table.lock().unwrap();
        Arc::clone(table.entry(key).or_insert_with(|| Arc::new(Name { bytes: vec![key.0 as u8], at: None })))
    }
    pub fn count(&self) -> usize {
        let table = self.table.lock().unwrap();
        table.len()
    }
}
#[test]
fn names() {
    let names = Names::default();
    let a = names.register((1, 2), b"one".to_vec());
    assert_eq!(names.get((1, 2)).as_deref(), Some(&*a));
    assert!(names.get((2, 1)).is_none());
    let b = names.register((1, 2), b"one".to_vec());
    assert_eq!(a, b);
    assert!(!names.release((1, 2), &a));
    assert_eq!(names.count(), 1);
    assert!(names.release((1, 2), &b));
    assert_eq!(names.count(), 0);
    let c = names.made((7, 8));
    let d = names.made((7, 8));
    assert!(Arc::ptr_eq(&c, &d));
    assert_eq!(c.bytes, [7]);
}

/// What comes out from under a lock refers to something else than what it holds.
pub struct Looked {
    known: Mutex<HashMap<Vec<u8>, u32>>,
}
impl Looked {
    fn with<R>(&self, f: impl FnOnce(&mut HashMap<Vec<u8>, u32>) -> R) -> R {
        let mut guard = self.known.lock().unwrap();
        f(&mut guard)
    }
    pub fn fresh(&self, names: &[&[u8]]) -> usize {
        let fresh: Vec<&[u8]> =
            self.with(|known| names.iter().copied().filter(|n| !n.contains(&0) && !known.contains_key(*n)).collect());
        self.with(|known| known.extend(fresh.iter().map(|n| (n.to_vec(), n.len() as u32))));
        fresh.iter().map(|n| n.len()).sum()
    }
    pub fn first<'a>(&self, names: &[&'a [u8]]) -> Option<&'a [u8]> {
        let known = self.known.lock().unwrap();
        names.iter().copied().find(|n| known.contains_key(*n))
    }
    pub fn split<'a>(&self, name: &'a [u8]) -> (Option<u32>, &'a [u8]) {
        self.with(|known| (known.get(name).copied(), &name[1..]))
    }
}
#[test]
fn refers_elsewhere() {
    let looked = Looked { known: Mutex::new(HashMap::from([(b"ab".to_vec(), 9)])) };
    let names: [&[u8]; 4] = [b"xyz", b"ab", b"a\0", b"q"];
    assert_eq!(looked.first(&names[2..]), None);
    assert_eq!((looked.fresh(&names), looked.fresh(&names)), (4, 0));
    assert_eq!(looked.first(&names[2..]), Some(&b"q"[..]));
    assert_eq!((looked.split(b"ab"), looked.split(b"no")), ((Some(9), &b"b"[..]), (None, &b"o"[..])));
}
/// The lock is dropped on the way, so it is a cell.
pub fn maybe(names: &[&[u8]], keep: bool) -> Option<Looked> {
    let looked = Looked { known: Mutex::new(HashMap::new()) };
    if names.len() > 1 && !keep {
        return None;
    }
    looked.fresh(names);
    vec![looked].into_iter().find(|l| l.first(names).is_some() && l.split(names[0]).1.is_empty())
}
#[test]
fn dropped_on_the_way() {
    assert!(maybe(&[b"a", b"b"], false).is_none());
    assert!(maybe(&[b"a", b"b"], true).is_some());
    assert!(maybe(&[b"ab", b"b"], true).is_none());
}

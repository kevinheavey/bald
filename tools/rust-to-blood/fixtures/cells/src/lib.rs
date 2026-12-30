//! Locks in lists, options and closures, which are cells in Blood.
use rayon::prelude::*;
use std::any::Any;
use std::collections::HashMap;
use std::path::PathBuf;
use std::sync::{Mutex, OnceLock, PoisonError};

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

/// Not in a copy.
#[derive(Default)]
pub struct Ahead(Lock<Option<Box<dyn Any + Send>>>);

impl Ahead {
    pub fn is_empty(&self) -> bool {
        self.0.with(|kept| kept.is_none())
    }

    pub fn keep(&self, facts: impl Any + Send) {
        self.0.with(|kept| *kept = Some(Box::new(facts)));
    }

    /// What was kept, if it is a `T`.
    pub fn take<T: Any + Send>(&self) -> Option<T> {
        let kept = self.0.with(Option::take)?;
        kept.downcast().ok().map(|facts| *facts)
    }
}

#[derive(Default)]
struct Early {
    name: String,
    ahead: Ahead,
}

#[test]
fn facts_of_any_type() {
    let all: Vec<Early> = (0..4).map(|i| Early { name: format!("e{i}"), ..Default::default() }).collect();
    all[0].ahead.keep(7u32);
    all[1].ahead.keep(vec![String::from("x")]);
    all[2].ahead.keep((1u8, all[2].name.clone()));
    assert_eq!(all.iter().filter(|e| e.ahead.is_empty()).count(), 1);
    assert_eq!((all[0].ahead.take::<u32>(), all[0].ahead.take::<u32>()), (Some(7), None));
    assert_eq!((all[1].ahead.take::<u32>(), all[1].ahead.is_empty()), (None, true));
    assert_eq!(all[2].ahead.take::<(u8, String)>(), Some((1, "e2".to_owned())));
    assert_eq!(all[3].ahead.take::<Vec<String>>(), None);
}

/// Not in a copy.
#[derive(Default)]
pub struct Kept(Lock<Option<Vec<u32>>>);

impl Kept {
    pub fn is_empty(&self) -> bool {
        self.0.with(|kept| kept.is_none())
    }

    pub fn keep(&self, list: Vec<u32>) {
        self.0.with(|kept| *kept = Some(list));
    }

    pub fn take(&self) -> Option<Vec<u32>> {
        self.0.with(Option::take)
    }
}

impl Clone for Kept {
    fn clone(&self) -> Self {
        Self::default()
    }
}

impl std::fmt::Debug for Kept {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "Kept({})", !self.is_empty())
    }
}

#[derive(Debug, Default)]
pub struct Object<'a> {
    name: &'a str,
    sizes: Vec<u32>,
    kept: Kept,
}

fn object<'a>(name: &'a str, sizes: &[u32]) -> Object<'a> {
    Object { name, sizes: sizes.to_vec(), ..Default::default() }
}

fn keep_all(objects: &[Object]) {
    for o in objects {
        if o.sizes.len() > 1 {
            o.kept.keep(o.sizes.iter().map(|n| n + 1).collect());
        }
    }
}

fn take_all(objects: &[Object]) -> Vec<u32> {
    let mut all = Vec::new();
    for (i, o) in objects.iter().enumerate() {
        let Some(kept) = o.kept.take() else {
            all.push(100 + i as u32);
            continue;
        };
        all.extend(kept);
    }
    all
}

#[test]
fn a_list_of_objects() {
    let mut objects = vec![object("a", &[1, 2]), object("b", &[]), object("c", &[5, 6, 7])];
    keep_all(&objects);
    assert_eq!(format!("{:?}", objects[0]), "Object { name: \"a\", sizes: [1, 2], kept: Kept(true) }");
    let copy = objects[0].kept.clone();
    assert_eq!((copy.is_empty(), objects[0].kept.is_empty()), (true, false));
    objects.reverse();
    let last = objects.pop().unwrap();
    assert_eq!(last.kept.take(), Some(vec![2, 3]));
    assert_eq!(take_all(&objects), [6, 7, 8, 101]);
    assert_eq!(take_all(&objects), [100, 101]);
}

#[test]
fn many_empty_ones() {
    let objects: Vec<Object> = (0..70_000).map(|_| object("x", &[])).collect();
    assert_eq!(objects.iter().filter(|o| o.kept.is_empty()).count(), 70_000);
    for o in &objects {
        o.kept.keep(vec![1]);
        assert_eq!(o.kept.take(), Some(vec![1]));
    }
}

pub fn lengths(objects: &[Object]) -> Vec<usize> {
    objects.par_iter().map(|o| o.name.len() + usize::from(o.kept.is_empty())).collect()
}

pub fn made(names: &[&'static str]) -> Vec<Object<'static>> {
    names
        .par_iter()
        .map(|name| {
            let o = object(name, &[3]);
            o.kept.keep(vec![name.len() as u32]);
            o
        })
        .collect()
}

#[test]
fn beside_parallel_work() {
    let objects = made(&["abc", "d"]);
    assert_eq!(lengths(&objects), [3, 1]);
    assert_eq!(take_all(&objects), [3, 1]);
    assert_eq!(lengths(&objects), [4, 2]);
}

type Places = Lock<HashMap<(usize, usize), PathBuf>>;

struct Table {
    places: Places,
    log: Mutex<Vec<String>>,
    count: Mutex<u32>,
}

fn tables(n: usize) -> Vec<Table> {
    let table =
        |i| Table { places: Lock::default(), log: Mutex::new(vec![format!("t{i}")]), count: Mutex::new(i as u32) };
    (0..n).map(table).collect()
}

fn noted(table: &Table, path: &str) -> usize {
    let mut log = table.log.lock().unwrap();
    log.push(path.to_owned());
    log.len()
}

fn raised(table: &Table, limit: u32) -> Option<u32> {
    let mut count = table.count.lock().unwrap();
    if *count >= limit {
        return None;
    }
    *count += 1;
    Some(*count)
}

fn raised_all(all: &[Table], limit: u32) -> u32 {
    let mut sum = 0;
    for table in all {
        let mut count = table.count.lock().unwrap();
        *count += 1;
        if *count == limit {
            continue;
        }
        let places = table.places.with(|p| p.len() as u32);
        if *count > limit {
            break;
        }
        sum += *count + places;
    }
    sum
}

#[test]
fn several_locks() {
    let all = tables(4);
    assert!(all[1].places.with(|p| p.insert((1, 2), PathBuf::from("a/b")).is_none()));
    assert!(!all[1].places.with(|p| p.insert((1, 2), PathBuf::from("c")).is_none()));
    assert_eq!((noted(&all[0], "x"), noted(&all[0], "y"), noted(&all[2], "x")), (2, 3, 2));
    assert_eq!((raised(&all[0], 1), raised(&all[0], 1), raised(&all[3], 9)), (Some(1), None, Some(4)));
    assert_eq!(raised_all(&all, 3), 2 + 3);
    assert_eq!(raised_all(&all, 3), 0);
    let logs: Vec<_> = all.into_iter().map(|t| (t.log.into_inner().unwrap(), t.places.into_inner().len())).collect();
    assert_eq!(logs[0], (vec!["t0".to_owned(), "x".into(), "y".into()], 0));
    assert_eq!(logs[1].1, 1);
}

#[derive(Debug, Default)]
struct Shown {
    names: Mutex<Vec<String>>,
    n: Mutex<Option<u8>>,
}

fn shown_while_held(all: &[Shown]) -> String {
    let mut n = all[0].n.lock().unwrap();
    *n = Some(3);
    format!("{all:?}")
}

#[test]
fn shown() {
    let all = vec![Shown { names: Mutex::new(vec!["a".into()]), n: Mutex::default() }];
    let names = "names: Mutex { data: [\"a\"], poisoned: false, .. }";
    assert_eq!(
        shown_while_held(&all),
        format!("[Shown {{ {names}, n: Mutex {{ data: \"<locked>\", poisoned: false, .. }} }}]")
    );
    assert_eq!(format!("{all:?}"), format!("[Shown {{ {names}, n: Mutex {{ data: Some(3), poisoned: false, .. }} }}]"));
    assert_eq!(
        format!("{:#?}", all[0].n),
        "Mutex {\n    data: Some(\n        3,\n    ),\n    poisoned: false,\n    ..\n}"
    );
}

fn perhaps(some: bool) -> Option<Lock<Vec<u32>>> {
    some.then(|| Lock::new(vec![4]))
}

#[test]
fn in_an_option() {
    assert_eq!(perhaps(true).map(Lock::into_inner), Some(vec![4]));
    assert!(perhaps(false).is_none());
}

fn first_long(objects: &[Object]) -> Option<usize> {
    let Some(o) = objects.iter().find(|o| o.sizes.len() > 1) else { return None };
    o.kept.keep(vec![1]);
    match objects.first() {
        Some(first) if first.kept.is_empty() => Some(0),
        Some(first) => first.kept.take().map(|list| list.len()),
        None => None,
    }
}

#[test]
fn references_in_an_option() {
    let objects = vec![object("a", &[]), object("b", &[1, 2])];
    assert_eq!((first_long(&objects), first_long(&objects[1..]), first_long(&objects[..1])), (Some(0), Some(1), None));
}

/// Blood would copy the lock.
#[test]
fn matched() {
    if let Some(lock) = &perhaps(true) {
        assert_eq!(lock.with(|list| list.pop()), Some(4));
    }
}

struct Counted {
    n: Mutex<u32>,
    step: u32,
}

fn moved_sometimes(n: u32) -> u32 {
    let lock = Mutex::new(n);
    let mut got = 0;
    if n > 3 {
        got = lock.into_inner().unwrap();
    }
    got + 1
}

fn returns_under_it(lock: &Mutex<u32>) -> u32 {
    let guard = lock.lock().unwrap();
    if *guard == 1 {
        return 7;
    }
    *guard
}

fn a_list_of_locks(n: u32) -> u32 {
    let locks: Vec<Lock<u32>> = (0..n).map(Lock::new).collect();
    locks.iter().map(|l| l.with(|n| *n)).sum()
}

fn locks_on_the_way(steps: &[u32]) -> usize {
    steps.iter().map(|&step| Counted { n: Mutex::new(1), step }).filter(|c| c.step > 1).count()
}

#[test]
fn on_some_ways() {
    let lock = Mutex::new(1);
    assert_eq!((moved_sometimes(4), moved_sometimes(2)), (5, 1));
    assert_eq!((returns_under_it(&lock), returns_under_it(&Mutex::new(3)), returns_under_it(&lock)), (7, 3, 7));
    assert_eq!((a_list_of_locks(4), locks_on_the_way(&[1, 2, 3])), (6, 2));
}

#[derive(Default)]
struct State {
    messages: Vec<String>,
    claimed: Vec<(u32, String)>,
}

/// Has a lock once it is used.
#[derive(Default)]
struct Later(OnceLock<Box<Lock<State>>>);

impl Later {
    fn state(&self) -> &Lock<State> {
        self.0.get_or_init(|| Box::new(Lock::new(State::default())))
    }

    fn push(&self, text: &str) {
        self.state().with(|state| state.messages.push(text.to_owned()));
    }

    fn claim(&self, name: &str, kind: u32) -> bool {
        self.state().with(|state| {
            if state.claimed.iter().any(|(k, n)| *k == kind && n == name) {
                return false;
            }
            state.claimed.push((kind, name.into()));
            true
        })
    }
}

#[test]
fn a_lock_in_a_cell() {
    let later = Later::default();
    assert_eq!((later.claim("a", 1), later.claim("a", 1), later.claim("a", 2)), (true, false, true));
    later.push("x");
    later.push("y");
    assert_eq!(later.state().with(|s| (s.messages.concat(), s.claimed.len())), ("xy".to_owned(), 2));
}

#[derive(Default)]
struct Passing {
    list: Mutex<Vec<u32>>,
    slot: Mutex<Option<String>>,
    n: Mutex<u32>,
}

impl Passing {
    fn put(&self, x: u32) -> usize {
        self.list.lock().unwrap().push(x);
        self.list.lock().unwrap().len()
    }

    fn sum(&self) -> u32 {
        self.list.lock().unwrap().iter().map(|x| x * 2).sum()
    }

    fn take(&self) -> Option<String> {
        self.slot.lock().unwrap().take()
    }

    fn length(&self) -> Option<usize> {
        Some(self.slot.lock().unwrap().as_ref()?.len() + self.list.lock().unwrap().len())
    }

    fn with<R>(&self, f: impl FnOnce(&mut Vec<u32>) -> R) -> R {
        f(&mut self.list.lock().unwrap())
    }
}

#[test]
fn guards_that_nothing_keeps() {
    let p = Passing::default();
    assert_eq!((p.put(3), p.put(4), p.sum()), (1, 2, 14));
    *p.n.lock().unwrap() = 5;
    *p.n.lock().unwrap() += 2;
    let n = *p.n.lock().unwrap();
    assert_eq!((n, *p.n.lock().unwrap()), (7, 7));
    *p.slot.lock().unwrap() = Some("text".to_owned());
    assert_eq!((p.length(), p.take(), p.take(), p.length()), (Some(6), Some("text".to_owned()), None, None));
    p.list.lock().unwrap()[0] += 10;
    assert_eq!(p.with(|list| list.pop()), Some(4));
    assert_eq!(p.with(|list| list[0]), 13);
}

fn in_conditions(p: &Passing) -> Vec<u32> {
    let mut seen = Vec::new();
    if p.list.lock().unwrap().is_empty() {
        p.list.lock().unwrap().extend([1, 2, 3]);
    }
    while p.list.lock().unwrap().len() > 2 && *p.n.lock().unwrap() < 9 {
        let last = p.list.lock().unwrap().pop();
        seen.extend(last);
        *p.n.lock().unwrap() += 1;
    }
    if let Some(x) = p.list.lock().unwrap().first() {
        seen.push(*x + 20);
    }
    match *p.n.lock().unwrap() {
        0 => seen.push(0),
        n if n > 100 => return seen,
        n => seen.push(n + 30),
    }
    let kind = match p.list.lock().unwrap().last() {
        Some(2) => 50,
        _ => 60,
    };
    seen.push(kind);
    while let Some(x) = p.list.lock().unwrap().pop() {
        if x == 1 {
            break;
        }
        seen.push(x);
    }
    for x in p.list.lock().unwrap().iter() {
        seen.push(*x);
    }
    let Some(name) = p.slot.lock().unwrap().take() else { return seen };
    seen.push(name.len() as u32);
    seen.push(p.put(1) as u32);
    seen
}

#[test]
fn guards_in_conditions() {
    let p = Passing::default();
    assert_eq!(in_conditions(&p), [3, 21, 31, 50, 2]);
    *p.slot.lock().unwrap() = Some("abc".into());
    *p.n.lock().unwrap() = 9;
    assert_eq!(in_conditions(&p), [21, 39, 60, 3, 2, 3, 1]);
    *p.n.lock().unwrap() = 101;
    assert_eq!(in_conditions(&p), [21]);
    assert_eq!(p.put(0), 2);
}

/// Rust ends the guard before the `else`.
fn locks_in_else(p: &Passing) -> usize {
    if let Some(name) = p.slot.lock().unwrap().as_ref() {
        name.len()
    } else {
        p.slot.lock().unwrap().insert("new".into()).len()
    }
}

/// Rust takes the lock after `sum` is done.
fn locks_on_the_right(p: &Passing) {
    *p.list.lock().unwrap() = vec![p.sum()];
}

#[test]
fn guards_in_another_order() {
    let p = Passing::default();
    p.put(4);
    locks_on_the_right(&p);
    assert_eq!((locks_in_else(&p), locks_in_else(&p), p.sum()), (3, 3, 16));
}

/// Blood's own `Mutex` does here.
pub struct Alone(Mutex<u64>);

#[test]
fn alone() {
    let one = Alone(Mutex::new(1));
    let mut n = one.0.lock().unwrap();
    *n += 1;
    assert_eq!(*n, 2);
}

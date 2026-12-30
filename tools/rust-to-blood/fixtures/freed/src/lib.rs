//! Arms that hold a `&mut` into a value, and give its place another value in a branch.
pub struct Later {
    pub list: Option<Vec<(usize, usize)>>,
    pub limit: usize,
}
impl Later {
    pub fn note(&mut self, name: usize, member: usize) {
        if let Some(list) = &mut self.list {
            if list.len() < self.limit {
                list.push((name, member));
            } else {
                self.list = None;
            }
        }
    }
}
pub enum Storage {
    Inline { values: [u32; 2], len: u8 },
    Heap(Vec<u32>),
}
pub struct Cus(Storage);
impl Cus {
    pub fn push(&mut self, value: u32) {
        match &mut self.0 {
            Storage::Inline { values, len } => {
                let used = usize::from(*len);
                if values[..used].contains(&value) {
                    return;
                }
                if used < values.len() {
                    values[used] = value;
                    *len += 1;
                } else {
                    let mut heap = Vec::with_capacity(8);
                    heap.extend_from_slice(values);
                    heap.push(value);
                    self.0 = Storage::Heap(heap);
                }
            }
            Storage::Heap(values) => {
                if values.last() != Some(&value) {
                    values.push(value);
                }
            }
        }
    }
}

#[derive(Debug, PartialEq)]
pub enum State {
    Open(Vec<u32>, String),
    Shut { why: String },
}

/// Leaves early after the assignment and before it, and in a loop.
pub fn step(state: &mut State, n: u32) -> u32 {
    let done = match state {
        State::Open(seen, name) => {
            for &old in seen.iter() {
                if old == n {
                    name.push('=');
                    return 1;
                }
            }
            if n > 9 {
                let why = format!("{name}{}", seen.len());
                *state = State::Shut { why };
                if n > 99 {
                    return 2;
                }
                3
            } else {
                match n {
                    0 => {
                        *state = State::Open(vec![7], "new".into());
                        4
                    }
                    1 => 5,
                    _ => {
                        seen.push(n);
                        name.push('+');
                        6
                    }
                }
            }
        }
        State::Shut { why } => {
            why.push('.');
            7
        }
    };
    done + 10
}

pub struct Slots {
    pub at: Vec<Option<Vec<u32>>>,
}

impl Slots {
    /// In a loop, at an index.
    pub fn trim(&mut self, most: usize) -> usize {
        let mut freed = 0;
        for i in 0..self.at.len() {
            if let Some(list) = &mut self.at[i] {
                list.push(0);
                if list.len() > most {
                    freed += list.len();
                    self.at[i] = None;
                } else {
                    continue;
                }
            }
            freed += 100;
        }
        freed
    }
}

/// Something comes after the branches.
pub fn goes_on(x: &mut Option<Vec<u32>>) -> u32 {
    let mut n = 0;
    if let Some(list) = x {
        if list.len() > 1 {
            *x = None;
        } else {
            list.push(1);
        }
        n += 1;
    }
    n
}

/// One way has no branch of its own.
pub fn no_else(x: &mut Option<Vec<u32>>) {
    if let Some(list) = x {
        list.push(1);
        if list.len() > 2 {
            *x = None;
        }
    }
}

/// The assignment is in a loop.
pub fn in_a_loop(x: &mut Option<Vec<u32>>) {
    if let Some(list) = x {
        list.push(1);
        if list.len() > 2 {
            for _ in 0..1 {
                *x = None;
            }
        } else {
            list.push(2);
        }
    }
}

#[test]
fn later() {
    let mut l = Later { list: Some(vec![]), limit: 2 };
    l.note(1, 2);
    l.note(3, 4);
    assert_eq!(l.list.as_ref().unwrap().len(), 2);
    l.note(3, 4);
    assert!(l.list.is_none());
    l.note(3, 4);
    assert!(l.list.is_none());
}
#[test]
fn cus() {
    let mut c = Cus(Storage::Inline { values: [0; 2], len: 0 });
    for i in [1, 1, 2, 2, 3, 3, 4] {
        c.push(i);
    }
    assert!(matches!(&c.0, Storage::Heap(v) if *v == [1, 2, 3, 4]));
}
#[test]
fn steps() {
    let mut s = State::Open(vec![3], "a".into());
    assert_eq!((step(&mut s, 3), step(&mut s, 1), step(&mut s, 5)), (1, 15, 16));
    assert_eq!(s, State::Open(vec![3, 5], "a=+".into()));
    assert_eq!(step(&mut s, 0), 14);
    assert_eq!(s, State::Open(vec![7], "new".into()));
    assert_eq!(step(&mut s, 10), 13);
    assert_eq!((step(&mut s, 0), &s), (17, &State::Shut { why: "new1.".into() }));
    let mut s = State::Open(vec![], "b".into());
    assert_eq!((step(&mut s, 100), &s), (2, &State::Shut { why: "b0".into() }));
}

#[test]
fn trims() {
    let mut s = Slots { at: vec![Some(vec![1]), None, Some(vec![1, 2]), Some(vec![])] };
    assert_eq!(s.trim(2), 203);
    assert_eq!(s.at, [Some(vec![1, 0]), None, None, Some(vec![0])]);
}

#[test]
fn others() {
    let mut x = Some(vec![5]);
    assert_eq!((goes_on(&mut x), goes_on(&mut x), goes_on(&mut x), &x), (1, 1, 0, &None));
}

#[test]
fn without_else() {
    let mut x = Some(vec![5]);
    no_else(&mut x);
    assert_eq!(x, Some(vec![5, 1]));
    no_else(&mut x);
    assert_eq!(x, None);
}

#[test]
fn looped() {
    let mut x = Some(vec![5]);
    in_a_loop(&mut x);
    in_a_loop(&mut x);
    assert_eq!(x, None);
}

#[derive(Debug, PartialEq, Clone)]
pub enum Expr {
    Num(u64),
    Align(Box<Expr>, Vec<u64>),
    Or(Box<Expr>, Box<Expr>),
}

/// An `if` without an `else` at the end of the arm.
pub fn prepare(e: &mut Expr, fold: bool) -> Result<(), String> {
    match e {
        Expr::Align(first, more) => {
            prepare(first, fold)?;
            more.push(1);
            if fold && more.len() > 1 {
                let value = more.iter().sum();
                if value > 90 {
                    return Err(format!("{value}"));
                }
                *e = Expr::Num(value);
            }
        }
        Expr::Or(a, b) => {
            prepare(a, fold)?;
            if **a == Expr::Num(3) {
                *e = Expr::Num(1);
            } else if fold {
                prepare(b, false)?;
            }
        }
        Expr::Num(n) => *n += 1,
    }
    Ok(())
}

/// The same with an `if let`.
pub fn last_let(e: &mut Expr) {
    if let Expr::Align(first, more) = e {
        more.push(5);
        if let Expr::Num(n) = **first {
            *e = Expr::Num(n);
        }
    }
}

#[test]
fn prepared() {
    let num = |n| Box::new(Expr::Num(n));
    let mut e = Expr::Align(num(4), vec![2]);
    assert_eq!((prepare(&mut e, false), &e), (Ok(()), &Expr::Align(num(5), vec![2, 1])));
    assert_eq!((prepare(&mut e, true), &e), (Ok(()), &Expr::Num(4)));
    let mut e = Expr::Align(num(4), vec![95]);
    assert_eq!((prepare(&mut e, true), &e), (Err("96".into()), &Expr::Align(num(5), vec![95, 1])));
    let mut e = Expr::Or(num(2), num(7));
    assert_eq!((prepare(&mut e.clone(), true), prepare(&mut e, true), &e), (Ok(()), Ok(()), &Expr::Num(1)));
    let mut e = Expr::Or(num(4), num(7));
    assert_eq!((prepare(&mut e, false), &e), (Ok(()), &Expr::Or(num(5), num(7))));
    assert_eq!((prepare(&mut e, true), &e), (Ok(()), &Expr::Or(num(6), num(8))));
}

#[test]
fn last_lets() {
    let mut e = Expr::Align(Box::new(Expr::Num(4)), vec![2]);
    last_let(&mut e);
    assert_eq!(e, Expr::Num(4));
}

pub enum High {
    Empty,
    One(u64, i64),
    Many(Vec<(u64, i64)>),
}
impl High {
    /// Two arms for one variant, the first with a guard, beside one that moves a list out.
    pub fn insert(&mut self, address: u64, value: i64, room: usize) -> i64 {
        match self {
            Self::Empty => {
                *self = Self::One(address, value);
                0
            }
            Self::One(key, previous) if *key == address => std::mem::replace(previous, value),
            Self::One(at, old) => {
                let mut list = Vec::with_capacity(room);
                list.push((*at, *old));
                list.push((address, value));
                *old += 1;
                let sum = *old;
                *self = Self::Many(list);
                sum
            }
            Self::Many(list) => {
                list.push((address, value));
                list.len() as i64
            }
        }
    }
    pub fn raise(&mut self, limit: i64) -> bool {
        match self {
            Self::Many(list) if limit > 5 => list.clear(),
            Self::Many(_) => return false,
            Self::One(_, value) if limit < 0 => *value = limit,
            Self::One(..) => return true,
            Self::Empty => *self = Self::Many(vec![(1, limit)]),
        }
        true
    }
    pub fn sum(&self) -> i64 {
        match self {
            Self::Empty => 0,
            Self::One(_, v) => *v,
            Self::Many(list) => 1000 + list.iter().map(|x| x.1).sum::<i64>(),
        }
    }
}

#[test]
fn highs() {
    let mut high = High::Empty;
    let steps = [(3, 5), (3, 7), (4, 1), (4, 2)].map(|(at, v)| (high.insert(at, v, 2), high.sum()));
    assert_eq!(steps, [(0, 5), (5, 7), (8, 1008), (3, 1010)]);
    let mut raised = Vec::new();
    for limit in [4, 6, 1] {
        raised.push((high.raise(limit), high.sum()));
    }
    high = High::One(1, 2);
    raised.push((high.raise(-3), high.sum()));
    raised.push((high.raise(3), high.sum()));
    high = High::Empty;
    raised.push((high.raise(3), high.sum()));
    assert_eq!(raised, [(false, 1010), (true, 1000), (false, 1000), (true, -3), (true, -3), (true, 1003)]);
}

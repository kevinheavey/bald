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

/// One of the ways has no branch.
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

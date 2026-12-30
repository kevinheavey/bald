//! Values that are used again while the variable with a `&mut` into them is still there.

#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Sizes {
    pub stack: u64,
    pub heap: u64,
    pub names: [u32; 4],
}

fn total(s: Sizes) -> u64 {
    s.stack * 10 + s.heap + u64::from(s.names[0])
}

/// A tuple with a chosen `&mut`, and then the whole value.
pub fn widths(valid: Sizes) -> Vec<(&'static str, u64)> {
    let mut found = Vec::new();
    for field in 0..2 {
        let mut changed = valid;
        let (name, value) = match field {
            0 => ("stack", &mut changed.stack),
            _ => ("heap", &mut changed.heap),
        };
        *value += 1;
        let all = total(changed);
        found.push((name, all));
        changed.stack = 0;
        found.push((name, total(changed)));
    }
    found
}

pub struct Lists {
    pub a: Vec<u32>,
    pub b: Vec<u32>,
}

/// Lists, which are swapped, and one that is chosen again.
pub fn lists(l: &mut Lists, first: bool) -> usize {
    let list = if first { &mut l.a } else { &mut l.b };
    list.push(1);
    let n = l.a.len() * 10 + l.b.len();
    let list = if first { &mut l.b } else { &mut l.a };
    list.push(2);
    if n > 20 {
        return l.b.len();
    }
    l.a.push(3);
    n
}

/// A tuple of them in a variable.
pub fn pair(l: &mut Lists, s: &mut Sizes, first: bool) -> usize {
    let fields = if first { (&mut s.stack, 5, &mut l.a) } else { (&mut s.heap, 6, &mut l.b) };
    *fields.0 = fields.1;
    if fields.2.len() > 1 {
        fields.2.push(8);
    }
    *fields.0 *= 2;
    l.a.len() * 10 + l.b.len()
}

/// The tuple as a whole.
pub fn whole_pair(s: &mut Sizes, first: bool) {
    let fields = if first { (&mut s.stack, 5) } else { (&mut s.heap, 6) };
    let other = fields;
    *other.0 = other.1;
}

/// A part of what was lent is lent in turn.
pub fn deeper(x: &mut (Lists, Lists), one: bool, a: bool) -> usize {
    let lists = if one { &mut x.0 } else { &mut x.1 };
    lists.a.push(1);
    let list = if a { &mut lists.a } else { &mut lists.b };
    list.push(2);
    x.0.a.len() * 1000 + x.0.b.len() * 100 + x.1.a.len() * 10 + x.1.b.len()
}

/// The value that a pattern took apart.
pub fn matched(x: &mut Option<Vec<u32>>) -> usize {
    if let Some(v) = x {
        v.push(1);
        let n = x.as_ref().map_or(0, |v| v.len());
        if n > 2 {
            return n;
        }
        *x = Some(vec![9; n]);
        n + 1
    } else {
        2
    }
}

/// Only on one of the ways is the value whole again.
pub fn sometimes(l: &mut Lists, first: bool, n: usize) -> usize {
    let list = if first { &mut l.a } else { &mut l.b };
    if n > 3 {
        return l.a.len();
    }
    list.push(1);
    list.len()
}

/// In the condition of an arm: without it, the value has to come back.
pub fn chained(x: &mut Option<Vec<u32>>, y: bool) {
    if let Some(v) = x
        && {
            v.push(1);
            v.len() > 2
        }
        && y
    {
        *x = None;
    }
}

#[derive(Clone, Debug, PartialEq)]
pub enum Kind {
    Pointer(u32),
    Const(u32),
    List { of: Vec<u32>, n: u32 },
    Named(String),
    Plain,
    Sized { n: u32 },
}

/// Several variants in one arm, last and before others, beside those that change.
pub fn mapped(k: &mut Kind, f: impl Fn(u32) -> u32) -> u32 {
    match k {
        Kind::Pointer(id) | Kind::Const(id) => {
            *id = f(*id);
            1
        }
        Kind::Plain | Kind::Sized { n: 3..=5 } => 2,
        Kind::List { of, .. } => {
            for x in of {
                *x = f(*x);
            }
            3
        }
        Kind::Named(_) | Kind::Plain | Kind::Sized { .. } => 4,
    }
}

/// In a loop inside.
pub fn looped(l: &mut Lists, first: bool) -> usize {
    let list = if first { &mut l.a } else { &mut l.b };
    list.push(1);
    let mut n = 0;
    for i in 0..2 {
        n += l.a.len() + i;
    }
    n
}

#[test]
fn changes_widths() {
    let s = Sizes { stack: 1, heap: 2, names: [5; 4] };
    assert_eq!(widths(s), [("stack", 27), ("stack", 7), ("heap", 18), ("heap", 8)]);
}

#[test]
fn changes_lists() {
    let mut l = Lists { a: vec![7], b: vec![] };
    assert_eq!((lists(&mut l, true), &l.a, &l.b), (20, &vec![7, 1, 3], &vec![2]));
    assert_eq!((lists(&mut l, false), &l.a, &l.b), (2, &vec![7, 1, 3, 2], &vec![2, 1]));
}

#[test]
fn changes_deeper() {
    let list = || Lists { a: vec![], b: vec![0; 3] };
    let mut x = (list(), list());
    assert_eq!(deeper(&mut x, true, true), 2303);
    assert_eq!(deeper(&mut x, false, false), 2314);
    assert_eq!((x.0.a, x.1.a, x.1.b), (vec![1, 2], vec![1], vec![0, 0, 0, 2]));
}

#[test]
fn changes_matched() {
    let mut x = Some(vec![5]);
    assert_eq!(matched(&mut x), 3);
    assert_eq!(x, Some(vec![9, 9]));
    assert_eq!(matched(&mut x), 3);
    assert_eq!(x, Some(vec![9, 9, 1]));
}

#[test]
fn on_one_way() {
    let mut l = Lists { a: vec![], b: vec![] };
    assert_eq!((sometimes(&mut l, true, 1), sometimes(&mut l, true, 5)), (1, 1));
}

#[test]
fn chains() {
    let mut x = Some(vec![5]);
    chained(&mut x, false);
    chained(&mut x, false);
    assert_eq!(x, Some(vec![5, 1, 1]));
}

#[test]
fn loops() {
    let mut l = Lists { a: vec![], b: vec![] };
    assert_eq!(looped(&mut l, true), 3);
}

#[test]
fn pairs() {
    let mut l = Lists { a: vec![1, 2], b: vec![] };
    let mut s = Sizes { stack: 1, heap: 2, names: [5; 4] };
    assert_eq!((pair(&mut l, &mut s, true), s.stack, s.heap), (30, 10, 2));
    assert_eq!((pair(&mut l, &mut s, false), s.stack, s.heap), (30, 10, 12));
}

#[test]
fn whole_pairs() {
    let mut s = Sizes { stack: 1, heap: 2, names: [5; 4] };
    whole_pair(&mut s, true);
    assert_eq!(s.stack, 5);
}

#[test]
fn maps() {
    let mut all = [
        Kind::Pointer(1),
        Kind::Const(2),
        Kind::List { of: vec![3, 4], n: 5 },
        Kind::Named("x".into()),
        Kind::Plain,
        Kind::Sized { n: 3 },
        Kind::Sized { n: 6 },
    ];
    let found: Vec<u32> = all.iter_mut().map(|k| mapped(k, |x| x + 10)).collect();
    assert_eq!(found, [1, 1, 3, 4, 2, 2, 4]);
    assert_eq!(all[..3], [Kind::Pointer(11), Kind::Const(12), Kind::List { of: vec![13, 14], n: 5 }]);
    assert_eq!(all[3..], [Kind::Named("x".into()), Kind::Plain, Kind::Sized { n: 3 }, Kind::Sized { n: 6 }]);
}

/// A later part of the condition takes a value out.
pub fn marks(names: &[u32], known: &mut Option<Vec<u32>>, on: bool) -> (u32, u32) {
    let (mut hits, mut others) = (0, 0);
    for &name in names {
        if name == 0 {
            others += 10;
        } else if on && name > 1 && known.get_or_insert_with(|| vec![2, 3]).contains(&name) {
            hits += 1;
        } else {
            others += 1;
        }
        if let Some(list) = known
            && list.len() < 4
        {
            list.push(name);
        }
    }
    (hits, others)
}

#[test]
fn marked() {
    let mut known = None;
    assert_eq!((marks(&[1, 0], &mut known, true), known.is_none()), ((0, 11), true));
    assert_eq!((marks(&[5, 5, 2, 0, 1], &mut known, true), known.clone()), ((2, 12), Some(vec![2, 3, 5, 5])));
    assert_eq!((marks(&[5, 7], &mut None, false), known.map(|k| k.len())), ((0, 2), Some(4)));
}

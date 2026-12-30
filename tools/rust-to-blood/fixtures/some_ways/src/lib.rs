#[derive(Clone, Debug, PartialEq)]
pub enum Expr {
    Num(u64),
    Name(String),
    Neg(Box<Expr>),
    Both(Box<Expr>, Box<Expr>),
    Cond(Box<Expr>, Box<Expr>, Box<Expr>),
    Align(Option<Box<Expr>>, Box<Expr>),
}

fn num(n: u64) -> Box<Expr> {
    Box::new(Expr::Num(n))
}

fn value(e: &Expr) -> Result<u64, String> {
    match e {
        Expr::Num(n) => Ok(*n),
        Expr::Name(name) => Err(name.clone()),
        Expr::Neg(e) => Ok(value(e)?.wrapping_neg()),
        Expr::Both(a, b) => Ok(value(a)? + value(b)?),
        Expr::Cond(c, a, b) => value(if value(c)? != 0 { a } else { b }),
        Expr::Align(a, b) => Ok(a.as_ref().map_or(Ok(0), |a| value(a))? / value(b)?),
    }
}

/// The call has one of two parts, or the whole gets another value on one of the ways.
pub fn fold(e: &mut Expr, most: u64) -> Result<(), String> {
    match e {
        Expr::Num(_) => {}
        Expr::Name(name) if name.is_empty() => *e = Expr::Num(0),
        Expr::Name(name) => return Err(name.clone()),
        Expr::Neg(of) => {
            fold(of, most)?;
            if let Expr::Num(n) = **of {
                *e = Expr::Num(n.wrapping_neg());
            }
        }
        Expr::Both(a, b) => {
            fold(a, most)?;
            let first = value(a)?;
            if first > most {
                *e = Expr::Num(first);
            } else {
                fold(b, most)?;
                if value(b)? == 0 {
                    return Ok(());
                }
                if value(b)? == 1 {
                    let next = Expr::Num(first + 1);
                    *e = next;
                }
            }
        }
        Expr::Align(None, _) if most == 0 => return Err("no value".into()),
        Expr::Align(Some(a), b) => {
            fold(a, most)?;
            fold(b, most)?;
            if value(b)? == 1 {
                *e = *a.clone();
            }
        }
        Expr::Align(None, b) => fold(b, most)?,
        Expr::Cond(c, a, b) => {
            fold(c, most)?;
            fold(if value(c)? != 0 { a } else { b }, most)?;
        }
    }
    Ok(())
}

fn add(to: &mut u32, by: u32) -> u32 {
    *to += by;
    *to
}

/// What the condition does comes first.
pub fn either(which: bool) -> (u32, u32, u32) {
    let (mut a, mut b, mut asked) = (1, 10, 0);
    let by = 2;
    let sum = add(
        if {
            asked += 1;
            which
        } {
            &mut a
        } else {
            &mut b
        },
        by + asked,
    );
    (a, b, sum)
}

#[derive(Debug, PartialEq)]
pub enum Pattern {
    Any,
    Name(String),
    Scoped(Box<(Pattern, Vec<u32>)>),
}

impl Pattern {
    pub fn scopes(&mut self) -> &mut Vec<u32> {
        if !matches!(self, Self::Scoped(_)) {
            let pattern = std::mem::replace(self, Self::Any);
            *self = Self::Scoped(Box::new((pattern, Vec::new())));
        }
        match self {
            Self::Scoped(scoped) => &mut scoped.1,
            Self::Any | Self::Name(_) => unreachable!(),
        }
    }
}

pub struct Spec {
    pub pattern: Pattern,
    pub count: u32,
}

pub fn add_scope(spec: &mut Spec, scope: u32) {
    spec.count += 1;
    spec.pattern.scopes().push(scope);
}

pub struct Name(Vec<u8>);

impl AsRef<[u8]> for Name {
    fn as_ref(&self) -> &[u8] {
        &self.0
    }
}

fn is_sort(word: impl AsRef<[u8]>) -> bool {
    matches!(word.as_ref(), b"SORT")
}

pub fn sorts(names: &[Name]) -> usize {
    names.iter().filter(|name| is_sort(name)).count() + usize::from(is_sort("SORT"))
}

/// A guard asks a closure about what `?` gives.
fn operator(s: &[u8], discard: impl FnOnce(&[u8]) -> bool) -> Option<u32> {
    let found = match *s.first()? {
        b'+' => 1,
        b'/' if discard(s) => return None,
        b'/' => 2,
        _ => 3,
    };
    Some(found)
}

pub fn operators(s: &[u8], asked: &mut u32) -> Option<u32> {
    operator(s, |s| {
        *asked += 1;
        s.len() > 1
    })
}

/// A copy of one of two parts takes the place of the whole.
pub fn choose(e: &mut Expr) {
    if let Expr::Cond(c, a, b) = e {
        let selected = if value(c) == Ok(0) { b } else { a };
        *selected.as_mut() = Expr::Neg(selected.clone());
        *e = *selected.clone();
    }
}

/// The text of each round is still looked at in the next one.
pub fn words(mut bytes: &[u8]) -> (String, usize) {
    let mut n = 0;
    let mut w = std::str::from_utf8(bytes).unwrap_or("");
    while w.starts_with('x') {
        n += w.len();
        bytes = &bytes[1..];
        w = std::str::from_utf8(bytes).unwrap_or("none");
    }
    (w.to_owned(), n)
}

/// The new value is looked at before the arm ends, which the translator can't follow.
pub fn seen_after(e: &mut Expr) -> bool {
    match e {
        Expr::Neg(of) => {
            let _ = fold(of, 9);
            if **of == Expr::Num(1) {
                *e = Expr::Num(2);
                return value(e) == Ok(2);
            }
            false
        }
        _ => true,
    }
}

#[test]
fn folds() {
    let mut e = Expr::Neg(num(3));
    fold(&mut e, 9).unwrap();
    assert_eq!(e, Expr::Num(3u64.wrapping_neg()));
    let mut e = Expr::Both(num(10), Box::new(Expr::Name("late".into())));
    fold(&mut e, 9).unwrap();
    assert_eq!(e, Expr::Num(10));
    assert_eq!(fold(&mut Expr::Both(num(1), Box::new(Expr::Name("late".into()))), 9), Err("late".into()));
    let mut e = Expr::Both(num(4), Box::new(Expr::Name(String::new())));
    fold(&mut e, 9).unwrap();
    assert_eq!(e, Expr::Both(num(4), num(0)));
    let mut e = Expr::Both(num(4), num(1));
    fold(&mut e, 9).unwrap();
    assert_eq!(e, Expr::Num(5));
    let mut e = Expr::Both(num(4), num(2));
    fold(&mut e, 9).unwrap();
    assert_eq!(e, Expr::Both(num(4), num(2)));
    let neg = |n| Box::new(Expr::Neg(num(n)));
    let mut e = Expr::Align(Some(neg(4)), num(1));
    fold(&mut e, 9).unwrap();
    assert_eq!(e, Expr::Num(4u64.wrapping_neg()));
    let mut e = Expr::Align(Some(neg(4)), neg(2));
    fold(&mut e, 9).unwrap();
    assert_eq!(e, Expr::Align(Some(num(4u64.wrapping_neg())), num(2u64.wrapping_neg())));
    let mut e = Expr::Align(None, neg(2));
    assert_eq!(fold(&mut e, 0), Err("no value".into()));
    fold(&mut e, 9).unwrap();
    assert_eq!(e, Expr::Align(None, num(2u64.wrapping_neg())));
    let mut e = Expr::Cond(num(0), neg(1), neg(2));
    fold(&mut e, 9).unwrap();
    assert_eq!(e, Expr::Cond(num(0), neg(1), num(2u64.wrapping_neg())));
}

#[test]
fn chooses() {
    assert_eq!(either(true), (4, 10, 4));
    assert_eq!(either(false), (1, 13, 13));
    assert_eq!(sorts(&[Name(b"SORT".to_vec()), Name(b"KEEP".to_vec())]), 2);
}

#[test]
fn scopes() {
    let mut spec = Spec { pattern: Pattern::Name("x".into()), count: 0 };
    add_scope(&mut spec, 7);
    add_scope(&mut spec, 8);
    assert_eq!(spec.count, 2);
    assert_eq!(spec.pattern, Pattern::Scoped(Box::new((Pattern::Name("x".into()), vec![7, 8]))));
}

#[test]
fn asks() {
    let mut asked = 0;
    assert_eq!(operators(b"", &mut asked), None);
    assert_eq!(operators(b"+/", &mut asked), Some(1));
    assert_eq!((operators(b"/", &mut asked), asked), (Some(2), 1));
    assert_eq!((operators(b"/*", &mut asked), asked), (None, 2));
    assert_eq!((operators(b"*", &mut asked), asked), (Some(3), 2));
    let mut e = Expr::Cond(num(0), num(1), num(2));
    choose(&mut e);
    assert_eq!(e, Expr::Neg(num(2)));
}

#[test]
fn rounds() {
    assert_eq!(words(b"xxab"), ("ab".into(), 7));
    assert_eq!(words(b"x\xff"), (String::new(), 0));
    assert_eq!(words(b""), (String::new(), 0));
}

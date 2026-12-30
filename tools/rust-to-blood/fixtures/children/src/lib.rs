#[derive(Clone, Debug, PartialEq)]
pub enum Expr {
    Num(u64),
    Name(String),
    Neg(Box<Expr>),
    Not(Box<Expr>),
    Tagged(u32, Box<Expr>),
    Both(char, Box<Expr>, Box<Expr>),
    Cond(Box<Expr>, Box<Expr>, Box<Expr>),
    Align(Option<Box<Expr>>, Box<Expr>),
    Chain(Box<Expr>, Vec<(char, Expr)>),
}

impl Expr {
    pub fn children_mut(&mut self) -> impl DoubleEndedIterator<Item = &mut Expr> {
        let (a, b, c, rest) = match self {
            Expr::Neg(a) | Expr::Not(a) | Expr::Tagged(_, a) => (Some(a.as_mut()), None, None, [].iter_mut()),
            Expr::Chain(a, rest) => (Some(a.as_mut()), None, None, rest.iter_mut()),
            Expr::Both(_, a, b) => (Some(a.as_mut()), Some(b.as_mut()), None, [].iter_mut()),
            Expr::Cond(c, a, b) => (Some(c.as_mut()), Some(a.as_mut()), Some(b.as_mut()), [].iter_mut()),
            Expr::Align(v, a) => (v.as_deref_mut(), Some(a.as_mut()), None, [].iter_mut()),
            _ => (None, None, None, [].iter_mut()),
        };
        a.into_iter().chain(b).chain(c).chain(rest.map(|(_, e)| e))
    }
}

/// Every number gets the next value, and a name ends it all.
pub fn count(e: &mut Expr, next: &mut u64) -> Result<(), String> {
    match e {
        Expr::Num(n) => {
            *n = *next;
            *next += 1;
        }
        Expr::Name(name) => return Err(std::mem::take(name)),
        _ => {
            for child in e.children_mut() {
                count(child, next)?;
            }
        }
    }
    Ok(())
}

/// The child is used more than once, and beside another value.
pub fn marks(e: &mut Expr) -> u32 {
    let mut seen = 0;
    for child in e.children_mut() {
        seen += marks(child);
        if let Expr::Num(n) = child {
            if *n > 5 {
                *child = Expr::Name("big".to_owned());
            } else {
                *n *= 2;
            }
            seen += 1;
        }
    }
    seen
}

/// A jump out of such a loop.
pub fn first(e: &mut Expr) {
    for child in e.children_mut() {
        if matches!(child, Expr::Num(_)) {
            *child = Expr::Num(0);
            break;
        }
    }
}

#[cfg(test)]
fn num(n: u64) -> Box<Expr> {
    Box::new(Expr::Num(n))
}

#[test]
fn every_child_in_order() {
    let mut e = Expr::Cond(
        Box::new(Expr::Neg(num(9))),
        Box::new(Expr::Align(None, num(9))),
        Box::new(Expr::Chain(
            Box::new(Expr::Align(Some(num(9)), num(9))),
            vec![('+', Expr::Num(9)), ('-', Expr::Both('*', num(9), Box::new(Expr::Tagged(3, num(9)))))],
        )),
    );
    let mut next = 1;
    assert_eq!(count(&mut e, &mut next), Ok(()));
    assert_eq!(next, 8);
    let numbered = Expr::Cond(
        Box::new(Expr::Neg(num(1))),
        Box::new(Expr::Align(None, num(2))),
        Box::new(Expr::Chain(
            Box::new(Expr::Align(Some(num(3)), num(4))),
            vec![('+', Expr::Num(5)), ('-', Expr::Both('*', num(6), Box::new(Expr::Tagged(3, num(7)))))],
        )),
    );
    assert_eq!(e, numbered);
    assert_eq!(marks(&mut e), 7);
    let big = || Box::new(Expr::Name("big".into()));
    let marked = Expr::Cond(
        Box::new(Expr::Neg(num(2))),
        Box::new(Expr::Align(None, num(4))),
        Box::new(Expr::Chain(
            Box::new(Expr::Align(Some(num(6)), num(8))),
            vec![('+', Expr::Num(10)), ('-', Expr::Both('*', big(), Box::new(Expr::Tagged(3, big()))))],
        )),
    );
    assert_eq!(e, marked);
}

#[test]
fn an_error_leaves_the_rest() {
    let mut e = Expr::Chain(num(9), vec![('+', Expr::Name("x".into())), ('+', Expr::Num(9))]);
    let mut next = 0;
    assert_eq!(count(&mut e, &mut next), Err("x".into()));
    assert_eq!(e, Expr::Chain(num(0), vec![('+', Expr::Name(String::new())), ('+', Expr::Num(9))]));
    assert_eq!(marks(&mut Expr::Name("y".into())), 0);
}

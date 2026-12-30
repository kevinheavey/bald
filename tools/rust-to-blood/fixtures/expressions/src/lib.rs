//! Trees of expressions: alternatives that bind, children as an iterator, and lists of names lent to a walk.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Name(Vec<u8>);
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum E {
    Num(u64),
    Dot,
    Addr(Name),
    Load(Name),
    Neg(Box<E>),
    Bin(u8, Box<E>, Box<E>),
    Other,
}

/// Alternatives that bind, in an `if let`.
pub fn one<'a>(e: &'a E, out: &mut Vec<&'a [u8]>) {
    if let E::Addr(name) | E::Load(name) = e {
        out.push(&name.0);
    }
}
/// Alternatives that bind different parts of a tuple.
pub fn step(e: &E) -> u64 {
    if e != &E::Other
        && let E::Bin(1, left, right) = e
        && let (E::Dot, E::Num(n)) | (E::Num(n), E::Dot) = (&**left, &**right)
    {
        *n
    } else {
        0
    }
}
pub fn guard(e: &E, v: u64) -> u64 {
    match e {
        E::Addr(s) | E::Load(s) if v == 7 => s.0.len() as u64,
        E::Neg(_) if v == 8 => 3,
        E::Addr(s) => 10 + s.0.len() as u64,
        E::Load(_) | E::Num(_) | E::Dot | E::Neg(_) | E::Bin(..) | E::Other => 99,
    }
}
pub fn pairs(e: &E, v: u64) -> u64 {
    match e {
        E::Neg(a) | E::Bin(_, a, _) if v > 7 && **a == E::Dot => 1,
        E::Neg(a) => pairs(a, v) + 1,
        _ => 0,
    }
}
pub fn early(e: &E) -> usize {
    let (E::Addr(n) | E::Load(n)) = e else { return 0 };
    n.0.len()
}
pub fn negated(e: &E) -> bool {
    !matches!(e, E::Addr(n) | E::Load(n) if n.0.is_empty())
}
pub fn same(a: &Box<E>, b: &Box<E>) -> bool {
    a == b
}
pub fn divide(a: i64, b: i64) -> i64 {
    a.wrapping_div(b) + a.wrapping_rem(b)
}
/// The minus sign belongs to what the casts and calls give.
pub fn below_zero() -> [i32; 5] {
    [
        -(300i32 as u8 as i32),
        -(200u8 as i8 as i32),
        (300i32 as u8 as i32).wrapping_neg(),
        -(2i32.pow(2)),
        std::cmp::Ordering::Less as i32,
    ]
}

#[cfg(test)]
mod tests {
    use super::*;
    fn n(x: &[u8]) -> Name {
        Name(x.to_vec())
    }
    #[test]
    fn all() {
        let (a, b) = (E::Addr(n(b"ab")), E::Load(n(b"abc")));
        let mut out = Vec::new();
        one(&a, &mut out);
        one(&b, &mut out);
        one(&E::Dot, &mut out);
        assert_eq!(out, [&b"ab"[..], b"abc"]);
        let dot = || Box::new(E::Dot);
        let num = |x| Box::new(E::Num(x));
        assert_eq!(step(&E::Bin(1, dot(), num(4))), 4);
        assert_eq!(step(&E::Bin(1, num(5), dot())), 5);
        assert_eq!(step(&E::Bin(1, num(5), num(6))), 0);
        assert_eq!(step(&E::Bin(2, num(5), dot())), 0);
        assert_eq!(
            [guard(&a, 7), guard(&b, 7), guard(&a, 1), guard(&b, 1), guard(&E::Neg(dot()), 8)],
            [2, 3, 12, 99, 3]
        );
        assert_eq!(
            [
                pairs(&E::Neg(dot()), 8),
                pairs(&E::Bin(0, dot(), num(1)), 9),
                pairs(&E::Neg(dot()), 1),
                pairs(&E::Dot, 8)
            ],
            [1, 1, 1, 0]
        );
        assert_eq!([early(&a), early(&b), early(&E::Dot)], [2, 3, 0]);
        assert!(negated(&a) && negated(&E::Dot) && !negated(&E::Load(n(b""))));
        assert!(same(&dot(), &dot()) && !same(&dot(), &num(1)));
        assert_eq!(divide(-7, 2), -4);
        assert_eq!(divide(i64::MIN, -1), i64::MIN);
        assert_eq!([divide(7, -1), divide(-9, 4), divide(9, -4)], [-7, -3, -1]);
    }
}
#[derive(Clone)]
pub enum Tree {
    Leaf(u32),
    One(Box<Tree>),
    Two(Box<Tree>, Box<Tree>),
    Many(Box<Tree>, Vec<(u8, Tree)>),
    Perhaps(Option<Box<Tree>>, Box<Tree>),
}
impl Tree {
    pub fn children(&self) -> impl Iterator<Item = &Tree> {
        let (a, b, rest) = match self {
            Tree::One(a) => (Some(a.as_ref()), None, [].iter()),
            Tree::Two(a, b) => (Some(a.as_ref()), Some(b.as_ref()), [].iter()),
            Tree::Many(a, rest) => (Some(a.as_ref()), None, rest.iter()),
            Tree::Perhaps(v, a) => (v.as_deref(), Some(a.as_ref()), [].iter()),
            Tree::Leaf(_) => (None, None, [].iter()),
        };
        a.into_iter().chain(b).chain(rest.map(|(_, e)| e))
    }
    pub fn any<'a>(&'a self, pred: &impl Fn(&'a Tree) -> bool) -> bool {
        pred(self) || self.children().any(|e| e.any(pred))
    }
    /// A closure that the walk passes on.
    pub fn holds(&self, n: u32) -> bool {
        self.any(&|t| matches!(t, Tree::Leaf(m) if *m == n))
    }
    pub fn bare(&self) -> bool {
        match self {
            Tree::Perhaps(None, _) => true,
            Tree::Leaf(_) => false,
            _ => self.children().any(Tree::bare),
        }
    }
    pub fn leaves(&self, out: &mut Vec<u32>) {
        if let Tree::Leaf(n) = self {
            out.push(*n);
        }
        for child in self.children() {
            child.leaves(out);
        }
    }
}
#[cfg(test)]
mod tree_tests {
    use super::*;
    #[test]
    fn walks() {
        let leaf = |n| Box::new(Tree::Leaf(n));
        let t = Tree::Many(
            Box::new(Tree::Two(leaf(1), leaf(2))),
            vec![(0, Tree::One(leaf(3))), (1, Tree::Perhaps(Some(leaf(4)), leaf(5)))],
        );
        let mut out = Vec::new();
        t.leaves(&mut out);
        assert_eq!(out, [1, 2, 3, 4, 5]);
        assert!(t.holds(5) && !t.holds(6) && !t.bare());
        assert!(Tree::One(Box::new(Tree::Perhaps(None, leaf(1)))).bare());
    }
}
impl Tree {
    /// The guard is a variable of the call before.
    pub fn guarded<'a>(&'a self, guard: Option<&Tree>, out: &mut Vec<(&'a u32, Option<u32>)>) {
        match self {
            Tree::Leaf(n) => out.push((n, guard.map(|g| g.size()))),
            Tree::Two(a, b) => {
                let mine = match guard {
                    Some(g) => Tree::One(Box::new(Tree::Leaf(g.size()))),
                    None => Tree::Leaf(0),
                };
                a.guarded(Some(&mine), out);
                b.guarded(guard, out);
            }
            _ => {
                for child in self.children() {
                    child.guarded(guard, out);
                }
            }
        }
    }
    pub fn size(&self) -> u32 {
        let mut n = 1;
        for child in self.children() {
            n += child.size();
        }
        n
    }
}
#[cfg(test)]
mod guard_tests {
    use super::*;
    #[test]
    fn guards() {
        let leaf = |n| Box::new(Tree::Leaf(n));
        let t =
            Tree::Two(Box::new(Tree::Two(leaf(1), leaf(2))), Box::new(Tree::Many(leaf(3), vec![(0, Tree::Leaf(4))])));
        let mut out = Vec::new();
        t.guarded(None, &mut out);
        t.guarded(Some(&t), &mut out);
        assert_eq!(
            out,
            [
                (&1, Some(2)),
                (&2, Some(1)),
                (&3, None),
                (&4, None),
                (&1, Some(2)),
                (&2, Some(2)),
                (&3, Some(7)),
                (&4, Some(7))
            ]
        );
    }
}
/// If the guard says no to the first, the second is tried.
pub fn either(pair: (Option<u32>, Option<u32>)) -> u32 {
    match pair {
        (Some(n), _) | (_, Some(n)) if n.count_ones() == 1 => n,
        _ => 0,
    }
}
/// The same inside another pattern.
pub fn either_within(pair: Option<(Option<u32>, Option<u32>)>) -> u32 {
    match pair {
        Some((Some(n), _) | (_, Some(n))) if n.count_ones() == 1 => n,
        _ => 0,
    }
}

/// A walk with two lists of names.
pub enum Ask {
    Is(Vec<u8>),
    Read(Vec<u8>),
    If(Box<Ask>, Box<Ask>, Box<Ask>),
}
impl Ask {
    pub fn reads<'a>(&'a self, out: &mut Vec<&'a [u8]>) {
        self.guarded_reads(out, &mut Vec::new());
    }
    fn guarded_reads<'a>(&'a self, out: &mut Vec<&'a [u8]>, known: &mut Vec<&'a [u8]>) {
        match self {
            Ask::Read(n) if !known.contains(&n.as_slice()) => out.push(n),
            Ask::If(c, a, b) => {
                c.guarded_reads(out, known);
                let guard = match &**c {
                    Ask::Is(n) => Some(n.as_slice()),
                    _ => None,
                };
                known.extend(guard);
                a.guarded_reads(out, known);
                if guard.is_some() {
                    known.pop();
                }
                b.guarded_reads(out, known);
            }
            _ => {}
        }
    }
}
#[cfg(test)]
mod ask_tests {
    use super::*;
    #[test]
    fn tries_the_next() {
        assert_eq!([either((Some(3), Some(4))), either((Some(8), Some(4))), either((Some(3), None))], [4, 8, 0]);
    }
    #[test]
    fn tries_the_next_within() {
        assert_eq!([either_within(Some((Some(3), Some(4)))), either_within(None)], [4, 0]);
    }
    #[test]
    fn reads() {
        let read = |n: &[u8]| Box::new(Ask::Read(n.to_vec()));
        let is = |n: &[u8]| Box::new(Ask::Is(n.to_vec()));
        let inside = Ask::If(is(b"b"), read(b"a"), read(b"b"));
        let whole = Ask::If(is(b"a"), Box::new(inside), Box::new(Ask::If(read(b"c"), read(b"a"), read(b"b"))));
        let mut out = Vec::new();
        whole.reads(&mut out);
        assert_eq!(out, [&b"b"[..], b"c", b"a", b"b"]);
    }
    #[test]
    fn signs() {
        assert_eq!(below_zero(), [-44, 56, -44, -4, -1]);
    }
}

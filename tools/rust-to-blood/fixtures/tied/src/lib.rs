//! Views that Blood ties to more than Rust does, a skipped range from its end, and structs with a `&dyn` that are
//! made for one call.
pub enum Tree {
    Sym(Box<[u8]>),
    Num(u64),
    Same(Box<Tree>),
    Start(String, Box<Tree>),
    Cond(Box<Tree>, Box<Tree>, Box<Tree>),
}

pub fn symbol<'e>(
    expr: &'e Tree,
    condition: &dyn Fn(&Tree) -> Option<u64>,
    segment: &dyn Fn(&str) -> Option<u64>,
) -> Option<&'e [u8]> {
    match expr {
        Tree::Sym(name) => Some(name),
        Tree::Same(inner) => symbol(inner, condition, segment),
        Tree::Start(name, default) if segment(name).is_none() => symbol(default, condition, segment),
        Tree::Cond(c, a, b) => match condition(c)? {
            0 => symbol(b, condition, segment),
            _ => symbol(a, condition, segment),
        },
        _ => None,
    }
}

pub fn lengths(list: &[Tree], given: &[(String, u64)]) -> Vec<(usize, u8)> {
    let mut out = Vec::new();
    for (i, expr) in list.iter().enumerate() {
        let condition = |e: &Tree| match e {
            Tree::Num(n) => Some(*n + i as u64),
            _ => None,
        };
        let segment = |name: &str| given.iter().find(|(n, _)| n == name).map(|g| g.1);
        if let Some(name) = symbol(expr, &condition, &segment) {
            out.push((i, name[0]));
        }
    }
    out
}

pub fn names<'e>(list: &'e [Tree], given: &[(String, u64)]) -> Vec<&'e [u8]> {
    let segment = |name: &str| given.iter().find(|(n, _)| n == name).map(|g| g.1);
    let mut out = Vec::new();
    for expr in list {
        if let Some(name) = symbol(expr, &|_| Some(1), &segment) {
            out.push(name);
        }
    }
    out
}

pub fn order(index: usize, later: usize, skip: usize) -> Vec<usize> {
    let mut out = Vec::new();
    for other in (0..index).chain((index..later).skip(skip).rev()) {
        out.push(other);
    }
    out
}

pub enum Expr {
    Num(u64),
    Sym(String),
    Both(Box<Expr>, Box<Expr>),
}

pub trait Env {
    fn value(&self, name: &str) -> u64;
}

pub struct Plain(pub u64);

impl Env for Plain {
    fn value(&self, name: &str) -> u64 {
        self.0 + name.len() as u64
    }
}

pub struct Asking<'a> {
    pub ask: &'a dyn Fn(&str) -> u64,
}

impl Env for Asking<'_> {
    fn value(&self, name: &str) -> u64 {
        (self.ask)(name)
    }
}

struct Bases<'a> {
    env: &'a dyn Env,
    depth: u8,
}

impl Bases<'_> {
    fn base(&mut self, e: &Expr) -> u64 {
        self.depth += 1;
        match e {
            Expr::Num(n) => *n,
            Expr::Sym(name) => self.env.value(name) + u64::from(self.depth),
            Expr::Both(a, b) => self.base(a) * 1000 + self.base(b),
        }
    }
}

pub fn found(e: &Expr, env: &dyn Env) -> bool {
    matches!(e, Expr::Num(3)) || Bases { env, depth: 0 }.base(e) > 7
}

fn separators(lld: bool) -> &'static [char] {
    if lld { &[','] } else { &[',', ':'] }
}

fn steps(kind: u8) -> &'static [u32] {
    match kind {
        0 => &[1, 2, 4],
        1 => &[],
        _ => &[9],
    }
}

pub fn words(text: &str, lld: bool) -> Vec<String> {
    text.split(separators(lld)).filter(|w| !w.is_empty()).map(str::to_owned).collect()
}

pub fn sum(kind: u8) -> u32 {
    let list = steps(kind);
    list.iter().sum::<u32>() + list.len() as u32
}

pub fn joined(kinds: &[u8]) -> Vec<u32> {
    let mut out = Vec::new();
    for &kind in kinds {
        out.extend_from_slice(steps(kind));
    }
    out
}

#[derive(Default)]
pub struct Seen {
    first: Option<String>,
    count: u32,
    names: Vec<String>,
}

impl Seen {
    fn check<'a>(&mut self, option: &str, spelling: &'a str) -> Result<(), &'a str> {
        if option.len() > 3 {
            return Err(spelling);
        }
        self.first.get_or_insert_with(|| spelling.to_owned());
        Ok(())
    }
}

/// The error is no view of what is changed.
pub fn checked(options: &[&str]) -> Vec<String> {
    let mut out = Vec::new();
    for option in options {
        let mut seen = Seen { names: vec![format!("+{option}")], ..Seen::default() };
        let text = format!("-{option}");
        if let Err(name) = seen.check(&text, &text) {
            out.push(format!("no {name}"));
        }
        seen.count += 1;
        out.extend(seen.names);
        out.extend(seen.first);
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    fn leaf(name: &str) -> Box<Tree> {
        Box::new(Tree::Sym(name.as_bytes().into()))
    }

    fn list() -> Vec<Tree> {
        vec![
            Tree::Same(leaf("a")),
            Tree::Start("text".to_owned(), leaf("b")),
            Tree::Start("data".to_owned(), leaf("c")),
            Tree::Cond(Box::new(Tree::Num(0)), leaf("d"), Box::new(Tree::Same(leaf("e")))),
            Tree::Cond(leaf("f"), leaf("g"), leaf("h")),
            Tree::Num(3),
        ]
    }

    #[test]
    fn follows() {
        let given = [("text".to_owned(), 3)];
        assert_eq!(lengths(&list(), &given), [(0, b'a'), (2, b'c'), (3, b'd')]);
        assert_eq!(names(&list(), &given), [&b"a"[..], b"c", b"d", b"g"]);
    }

    fn sym(name: &str) -> Box<Expr> {
        Box::new(Expr::Sym(name.to_owned()))
    }

    #[test]
    fn orders() {
        assert_eq!(order(2, 5, 1), [0, 1, 4, 3]);
        assert_eq!(order(2, 2, 1), [0, 1]);
        assert_eq!(order(1, 3, 9), [0]);
    }

    #[test]
    fn objects() {
        let more = 5;
        let ask = |name: &str| name.len() as u64 + more;
        let asking = Asking { ask: &ask };
        assert!(found(&sym("ab"), &asking));
        assert!(!found(&sym(""), &asking));
        assert!(!found(&sym("ab"), &Plain(4)));
        assert!(found(&Expr::Both(sym("a"), sym("b")), &Plain(4)));
    }

    #[test]
    fn lists() {
        assert_eq!(words("a,b:c", true), ["a", "b:c"]);
        assert_eq!(words("a,b:c", false), ["a", "b", "c"]);
        assert_eq!([sum(0), sum(1), sum(2)], [10, 0, 10]);
        assert_eq!(joined(&[2, 1, 0]), [9, 1, 2, 4]);
    }

    #[test]
    fn errors() {
        assert_eq!(checked(&["a", "bcd"]), ["+a", "-a", "no -bcd", "+bcd"]);
    }
}

pub struct Two<'a> {
    input: &'a str,
    at: usize,
    seen: Vec<u8>,
}

fn next<'a>(input: &'a str, at: &mut usize, seen: &mut Vec<u8>) -> Option<&'a str> {
    let rest = input.get(*at..).filter(|r| !r.is_empty())?;
    let mut sum = 0;
    while (match rest.as_bytes().get(sum) {
        Some(b) => *b,
        None => return None,
    }) != b';'
    {
        sum += 1;
    }
    seen.push(sum as u8);
    *at += sum + 1;
    Some(&rest[..sum])
}

impl<'a> Two<'a> {
    /// Its result goes straight on, so nothing is changed after the call.
    fn last(&mut self) -> Option<&'a str> {
        next(self.input, &mut self.at, &mut self.seen)
    }

    pub fn returned(&mut self, twice: bool) -> Option<&'a str> {
        if twice {
            self.last()?;
            return next(self.input, &mut self.at, &mut self.seen);
        }
        self.at = 0;
        self.last()
    }
}

#[test]
fn goes_straight_on() {
    let mut two = Two { input: "ab;c;;d", at: 0, seen: Vec::new() };
    assert_eq!(two.returned(true), Some("c"));
    assert_eq!(two.returned(false), Some("ab"));
    assert_eq!(two.returned(true), Some(""));
    assert_eq!(two.returned(true), None);
    assert_eq!(two.seen, [2, 1, 2, 1, 0]);
}

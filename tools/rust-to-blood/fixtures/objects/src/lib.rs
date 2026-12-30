//! A `&dyn Trait` made from a struct that holds a `&dyn Fn`.
pub trait Env {
    fn size(&self) -> u64;
    fn defined(&self, name: &[u8]) -> bool;
    fn named(&self, name: &[u8], or: u64) -> Option<u64>;
}
/// The defaults for an environment that lacks a fact.
pub trait Base {
    fn size(&self) -> u64 {
        1
    }
    fn defined(&self, name: &[u8]) -> bool;
    fn named(&self, name: &[u8], or: u64) -> Option<u64> {
        Base::defined(self, name).then_some(or)
    }
}
impl<T: Base> Env for T {
    fn size(&self) -> u64 {
        Base::size(self)
    }
    fn defined(&self, name: &[u8]) -> bool {
        Base::defined(self, name)
    }
    fn named(&self, name: &[u8], or: u64) -> Option<u64> {
        Base::named(self, name, or)
    }
}
pub struct Fixed {
    names: Vec<Vec<u8>>,
}
impl Base for Fixed {
    fn size(&self) -> u64 {
        self.names.len() as u64
    }
    fn defined(&self, name: &[u8]) -> bool {
        self.names.iter().any(|n| n == name)
    }
}
pub struct Asked<'a> {
    defined: &'a dyn Fn(&[u8]) -> bool,
    size: u64,
}
impl Base for Asked<'_> {
    fn size(&self) -> u64 {
        self.size
    }
    fn defined(&self, name: &[u8]) -> bool {
        (self.defined)(name)
    }
}

pub enum Tree {
    Size,
    Name(Vec<u8>),
    Sum(Box<Tree>, Box<Tree>),
}
struct Walk<'a> {
    env: &'a dyn Env,
    seen: Vec<u64>,
    scope: Option<&'a [u8]>,
}
impl<'a> Walk<'a> {
    fn new(env: &'a dyn Env, scope: Option<&'a [u8]>) -> Self {
        Self { env, seen: Vec::new(), scope }
    }
    fn walk(&mut self, t: &Tree) -> u64 {
        let found = match t {
            Tree::Size => self.env.size(),
            Tree::Name(n) if self.scope.is_some_and(|s| s == n) => 100,
            Tree::Name(n) => u64::from(self.env.defined(n)) + self.env.named(n, 10).unwrap_or(0),
            Tree::Sum(a, b) => self.walk(a) + self.walk(b),
        };
        self.seen.push(found);
        found
    }
}
pub fn total(t: &Tree, env: &dyn Env) -> u64 {
    total_in(t, env, None)
}
pub fn total_in(t: &Tree, env: &dyn Env, scope: Option<&[u8]>) -> u64 {
    let mut walk = Walk::new(env, scope);
    let total = walk.walk(t);
    total * 1000 + walk.seen.len() as u64
}
impl Tree {
    pub fn holds(&self, defined: &dyn Fn(&[u8]) -> bool) -> bool {
        struct Only<'a>(&'a dyn Fn(&[u8]) -> bool);
        impl Base for Only<'_> {
            fn defined(&self, name: &[u8]) -> bool {
                (self.0)(name)
            }
        }
        total(self, &Only(defined)) >= 11_000
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    fn tree() -> Tree {
        let name = |n: &[u8]| Box::new(Tree::Name(n.to_vec()));
        Tree::Sum(Box::new(Tree::Sum(name(b"a"), name(b"b"))), Box::new(Tree::Size))
    }
    #[test]
    fn one_that_holds_no_function() {
        let fixed = Fixed { names: vec![b"a".to_vec(), b"c".to_vec(), b"d".to_vec()] };
        assert_eq!(total(&tree(), &fixed), 14_005);
        assert_eq!(total_in(&tree(), &fixed, Some(b"b")), 114_005);
    }
    #[test]
    fn one_that_asks_a_closure() {
        let wanted = b"b".to_vec();
        let asked = Asked { defined: &|n| n == wanted, size: 7 };
        assert_eq!(total(&tree(), &asked), 18_005);
        let env: &dyn Env = &asked;
        assert_eq!(env.named(b"b", 3), Some(3));
        assert_eq!(env.named(b"c", 3), None);
        assert_eq!(total_in(&tree(), env, Some(b"a")), 118_005);
    }
    #[test]
    fn one_made_in_a_method() {
        assert!(tree().holds(&|n| n == b"a"));
        assert!(!tree().holds(&|n| n == b"z"));
    }
}

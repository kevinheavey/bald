//! Types that are different in Rust and the same in Blood: `char` and `u32`, a path and a list of bytes.

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

#[derive(Debug, Clone, PartialEq, PartialOrd, Eq, Ord)]
struct W<T> {
    a: T,
    b: Option<T>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum E {
    A(char),
    B(u32),
    C { x: Option<char>, y: Option<u32> },
}

trait Name {
    fn name(&self) -> String;
}
impl Name for char {
    fn name(&self) -> String {
        format!("c{self}")
    }
}
impl Name for u32 {
    fn name(&self) -> String {
        format!("n{self}")
    }
}
impl Name for usize {
    fn name(&self) -> String {
        "us".into()
    }
}
impl Name for u64 {
    fn name(&self) -> String {
        "u6".into()
    }
}
impl<T: Name> Name for Vec<T> {
    fn name(&self) -> String {
        self.iter().map(|x| x.name()).collect()
    }
}
impl<T: Name> Name for Option<T> {
    fn name(&self) -> String {
        self.as_ref().map_or("-".into(), |x| x.name())
    }
}

fn show<T: std::fmt::Debug>(x: &T) -> String {
    format!("{x:?}")
}

pub fn opt_char_int() -> String {
    format!("{:?} {:?} {:?} {:?}", Some('a'), Some(97u32), Some(97usize), None::<char>)
}

pub fn vec_char_int() -> String {
    let v = vec!['a', '\n'];
    let w = vec![97u32];
    format!("{v:?} {w:?} {:?} {:?}", &v[..1], &w[..])
}

pub fn pair_char_int() -> String {
    format!("{:?} {:?} {:?} {:?}", ('a', 1u32), (1u32, 'a'), ('a', 'b'), (1u32, 2u32))
}

pub fn struct_char_int() -> String {
    let a = W { a: 'a', b: Some('b') };
    let b = W { a: 1u32, b: None };
    let c = W { a: 5usize, b: Some(6) };
    format!("{a:?} {b:?} {c:?}")
}

pub fn enum_char_int() -> String {
    format!("{:?} {:?} {:?}", E::A('x'), E::B(7), E::C { x: Some('y'), y: Some(8) })
}

pub fn result_char_int() -> String {
    let a: Result<char, u32> = Ok('a');
    let b: Result<u32, char> = Ok(1);
    let c: Result<char, u32> = Err(2);
    let d: Result<u32, char> = Err('q');
    format!("{a:?} {b:?} {c:?} {d:?}")
}

pub fn map_char_int() -> String {
    let a: BTreeMap<char, u32> = [('a', 1)].into();
    let b: BTreeMap<u32, char> = [(1, 'a')].into();
    let c: BTreeSet<char> = ['z'].into();
    let d: BTreeSet<u32> = [9].into();
    format!("{a:?} {b:?} {c:?} {d:?}")
}

pub fn generic_show() -> String {
    format!("{} {} {} {} {}", show(&'a'), show(&97u32), show(&Some('a')), show(&Some(97u32)), show(&vec![Some('b')]))
}

pub fn generic_name() -> String {
    format!(
        "{} {} {} {} {} {}",
        'a'.name(),
        97u32.name(),
        vec!['a', 'b'].name(),
        vec![1u32, 2].name(),
        Some('q').name(),
        Some(3u32).name()
    )
}

pub fn path_eq() -> String {
    let a = Some(PathBuf::from("a//b"));
    let b = Some(PathBuf::from("a/b"));
    let c = Some(b"a//b".to_vec());
    let d = Some(b"a/b".to_vec());
    format!("{} {} {}", a == b, c == d, vec![PathBuf::from("x/")] == vec![PathBuf::from("x")])
}

pub fn path_debug() -> String {
    let a = Some(PathBuf::from("a b"));
    let c = Some(b"ab".to_vec());
    let e = vec![Path::new("q")];
    format!("{a:?} {c:?} {e:?} {:?}", (Path::new("z"), "z"))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn opt_char_int_is() {
        assert_eq!(opt_char_int(), "Some('a') Some(97) Some(97) None");
    }

    #[test]
    fn vec_char_int_is() {
        assert_eq!(vec_char_int(), "['a', '\\n'] [97] ['a'] [97]");
    }

    #[test]
    fn pair_char_int_is() {
        assert_eq!(pair_char_int(), "('a', 1) (1, 'a') ('a', 'b') (1, 2)");
    }

    #[test]
    fn struct_char_int_is() {
        assert_eq!(struct_char_int(), "W { a: 'a', b: Some('b') } W { a: 1, b: None } W { a: 5, b: Some(6) }");
    }

    #[test]
    fn enum_char_int_is() {
        assert_eq!(enum_char_int(), "A('x') B(7) C { x: Some('y'), y: Some(8) }");
    }

    #[test]
    fn result_char_int_is() {
        assert_eq!(result_char_int(), "Ok('a') Ok(1) Err(2) Err('q')");
    }

    #[test]
    fn map_char_int_is() {
        assert_eq!(map_char_int(), "{'a': 1} {1: 'a'} {'z'} {9}");
    }

    #[test]
    fn generic_show_is() {
        assert_eq!(generic_show(), "'a' 97 Some('a') Some(97) [Some('b')]");
    }

    #[test]
    fn generic_name_is() {
        assert_eq!(generic_name(), "ca n97 cacb n1n2 cq n3");
    }

    #[test]
    fn path_eq_is() {
        assert_eq!(path_eq(), "true false true");
    }

    #[test]
    fn path_debug_is() {
        assert_eq!(path_debug(), "Some(\"a b\") Some([97, 98]) [\"q\"] (\"z\", \"z\")");
    }
}

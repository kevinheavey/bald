//! Values whose evaluation changes something, where Blood would run them in another order than Rust.

use std::cell::Cell;
use std::sync::atomic::{AtomicU64, Ordering};

fn say(t: &mut Vec<i64>, x: i64) -> i64 {
    t.push(x);
    x
}
fn bump(n: &mut i64) -> i64 {
    *n += 1;
    *n
}
fn at(n: &mut usize) -> usize {
    *n += 1;
    *n - 1
}
fn shown(v: &[i64]) -> String {
    let mut s = String::new();
    for x in v {
        s.push_str(&x.to_string());
        s.push(' ');
    }
    s
}

#[derive(Debug, Clone, Copy)]
struct P {
    a: i64,
    b: i64,
    c: i64,
}

pub fn struct_base() -> String {
    let mut n = 0;
    let q = P { a: 7, b: 8, c: 9 };
    let p = P { b: bump(&mut n), ..P { a: bump(&mut n), ..q } };
    format!("{p:?}")
}

pub fn assign_index() -> String {
    let mut v = vec![0i64; 4];
    let mut i = 0;
    v[at(&mut i)] = i as i64 + 5;
    format!("{v:?} {i}")
}

pub fn compound_index() -> String {
    let mut v = vec![1i64; 4];
    let mut i = 0;
    v[at(&mut i)] += i as i64 * 10;
    format!("{v:?} {i}")
}

pub fn compound_self2() -> String {
    let mut n = 5;
    n -= bump(&mut n);
    n.to_string()
}

pub fn unwrap_or() -> String {
    let mut t = vec![];
    let r = Some(say(&mut t, 1)).unwrap_or(say(&mut t, 2));
    format!("{r} {}", shown(&t))
}

pub fn format_order() -> String {
    let mut n = 0;
    format!("{1} {0} {1}", bump(&mut n), bump(&mut n))
}

pub fn oob_after_effect() -> String {
    let v = vec![1, 2];
    let mut i = 5;
    let _ = v[at(&mut i)];
    "no".into()
}

pub fn wild_array() -> String {
    let v = [1, 2];
    let mut i = 5;
    let _ = v[at(&mut i)];
    "no".into()
}

pub fn wild_ok() -> String {
    let v = vec![1, 2];
    let mut i = 0;
    let _ = v[at(&mut i)];
    let _ = v[at(&mut i)];
    i.to_string()
}

pub fn wild_field() -> String {
    let v = vec![P { a: 1, b: 2, c: 3 }];
    let mut i = 1;
    let _ = v[at(&mut i)].a;
    i.to_string()
}

pub fn format_block() -> String {
    let mut n = 0;
    format!(
        "{} {} {:?}",
        bump(&mut n),
        {
            n += 5;
            n
        },
        Some(bump(&mut n))
    )
}

pub fn opt_replace() -> String {
    let mut o = Some(1);
    let r = o.unwrap_or({
        o = None;
        5
    });
    format!("{r} {o:?}")
}

pub fn ok_or_sub() -> String {
    let mut t = vec![];
    let r: Result<i64, i64> = Some(say(&mut t, 1)).ok_or(say(&mut t, 2));
    format!("{r:?} {}", shown(&t))
}

pub fn map_or_sub() -> String {
    let mut t = vec![];
    let r = Some(say(&mut t, 1)).map_or(say(&mut t, 2), |x| x + 1);
    format!("{r:?} {}", shown(&t))
}

pub fn or_sub() -> String {
    let mut t = vec![];
    let r = Some(say(&mut t, 1)).or(Some(say(&mut t, 2)));
    format!("{r:?} {}", shown(&t))
}

pub fn format_width() -> String {
    let mut n = 0;
    format!("{:>1$}|{:.2$}", bump(&mut n), bump(&mut n) as usize * 3, bump(&mut n) as usize)
}

pub fn clamp() -> String {
    let mut n = 0;
    let r = bump(&mut n).clamp(bump(&mut n), bump(&mut n));
    format!("{r} {n}")
}

pub fn insert() -> String {
    let mut v = vec![5, 6, 7, 8];
    let mut i = 1;
    v.insert(at(&mut i), i);
    format!("{v:?} {i}")
}

pub fn cell_index() -> String {
    fn s(c: &Cell<usize>) -> usize {
        c.set(c.get() + 1);
        c.get()
    }
    let c = Cell::new(0);
    let mut v = [1, 2, 3, 4, 5];
    v[s(&c)] = c.get();
    v[c.get()] += s(&c);
    v[c.get()] = s(&c);
    v[s(&c)] += c.get() * 10;
    format!("{v:?} {}", c.get())
}

pub fn cell_format() -> String {
    fn s(c: &Cell<usize>) -> usize {
        c.set(c.get() + 1);
        c.get()
    }
    let c = Cell::new(0);
    format!("{1} {0} {2}", s(&c), s(&c), c.get())
}

pub fn cell_opt() -> String {
    fn s(c: &Cell<i32>) -> i32 {
        c.set(c.get() * 2 + 1);
        c.get()
    }
    let c = Cell::new(1);
    let r = Some(s(&c)).unwrap_or(s(&c));
    let q = Some(c.get()).map_or(s(&c), |x| x);
    let p = s(&c).max(s(&c) - 100);
    format!("{r} {q} {p} {}", c.get())
}

pub fn cell_struct_base() -> String {
    #[derive(Debug, Clone, Copy)]
    struct Q {
        a: i32,
        b: i32,
        c: i32,
    }
    fn s(c: &Cell<i32>) -> i32 {
        c.set(c.get() + 1);
        c.get()
    }
    fn q(c: &Cell<i32>) -> Q {
        let a = s(c);
        Q { a, b: a, c: a }
    }
    let c = Cell::new(0);
    let r = Q { b: s(&c), ..q(&c) };
    format!("{r:?}")
}

pub fn atomic_order() -> String {
    let a = AtomicU64::new(1);
    fn s(a: &AtomicU64) -> u64 {
        a.fetch_add(1, Ordering::Relaxed)
    }
    let r = s(&a) * 100 + a.load(Ordering::Relaxed) * 10 + s(&a);
    let mut v = [0u64; 6];
    v[s(&a) as usize] = a.load(Ordering::Relaxed);
    format!("{r} {v:?} {1} {0}", s(&a), s(&a))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn struct_base_is() {
        assert_eq!(struct_base(), "P { a: 2, b: 1, c: 9 }");
    }

    #[test]
    fn assign_index_is() {
        assert_eq!(assign_index(), "[5, 0, 0, 0] 1");
    }

    #[test]
    fn compound_index_is() {
        assert_eq!(compound_index(), "[1, 1, 1, 1] 1");
    }

    #[test]
    fn compound_self2_is() {
        assert_eq!(compound_self2(), "0");
    }

    #[test]
    fn unwrap_or_is() {
        assert_eq!(unwrap_or(), "1 1 2 ");
    }

    #[test]
    fn format_order_is() {
        assert_eq!(format_order(), "2 1 2");
    }

    #[test]
    #[should_panic]
    fn oob_after_effect_panics() {
        oob_after_effect();
    }

    #[test]
    #[should_panic]
    fn wild_array_panics() {
        wild_array();
    }

    #[test]
    fn wild_ok_is() {
        assert_eq!(wild_ok(), "2");
    }

    #[test]
    #[should_panic]
    fn wild_field_panics() {
        wild_field();
    }

    #[test]
    fn format_block_is() {
        assert_eq!(format_block(), "1 6 Some(7)");
    }

    #[test]
    fn opt_replace_is() {
        assert_eq!(opt_replace(), "1 None");
    }

    #[test]
    fn ok_or_sub_is() {
        assert_eq!(ok_or_sub(), "Ok(1) 1 2 ");
    }

    #[test]
    fn map_or_sub_is() {
        assert_eq!(map_or_sub(), "2 1 2 ");
    }

    #[test]
    fn or_sub_is() {
        assert_eq!(or_sub(), "Some(1) 1 2 ");
    }

    #[test]
    fn format_width_is() {
        assert_eq!(format_width(), "     1|6");
    }

    #[test]
    fn clamp_is() {
        assert_eq!(clamp(), "2 3");
    }

    #[test]
    fn insert_is() {
        assert_eq!(insert(), "[5, 2, 6, 7, 8] 2");
    }

    #[test]
    fn cell_index_is() {
        assert_eq!(cell_index(), "[1, 0, 5, 3, 35] 4");
    }

    #[test]
    fn cell_format_is() {
        assert_eq!(cell_format(), "2 1 2");
    }

    #[test]
    fn cell_opt_is() {
        assert_eq!(cell_opt(), "3 7 31 63");
    }

    #[test]
    fn cell_struct_base_is() {
        assert_eq!(cell_struct_base(), "Q { a: 2, b: 1, c: 2 }");
    }

    #[test]
    fn atomic_order_is() {
        assert_eq!(atomic_order(), "122 [0, 0, 0, 3, 0, 0] 5 4");
    }
}

//! A `&mut` into a `Box` or an atomic, and slices that give their parts away.

macro_rules! say { ($o:expr, $($t:tt)*) => { $o.push_str(&format!($($t)*)) } }
use std::sync::atomic::{AtomicU64, Ordering};
#[derive(Debug, Clone, PartialEq)]
pub struct T {
    v: Vec<u32>,
    n: u32,
}

#[derive(Debug, Clone, PartialEq)]
pub struct U {
    t: Box<T>,
    k: u32,
}

#[test]
fn box_field() {
    let mut out = String::new();
    let mut b = Box::new(T { v: vec![1], n: 2 });
    b.n += 1;
    b.v.push(7);
    b.v[0] = 9;
    *b.v.last_mut().unwrap() += 1;
    say!(out, "{:?} {}", b.v, b.n);
    assert_eq!(out, "[9, 8] 3");
}

#[test]
fn box_whole() {
    let mut out = String::new();
    let mut b = Box::new(5u32);
    *b += 1;
    let r = &mut *b;
    *r *= 2;
    *b = *b + 1;
    say!(out, "{}", *b);
    assert_eq!(out, "13");
}

#[test]
fn box_arg() {
    let mut out = String::new();
    fn f(t: &mut T, x: u32) {
        t.v.push(x);
        t.n += x;
    }
    let mut b = Box::new(T { v: vec![], n: 0 });
    f(&mut b, 3);
    f(&mut b, 4);
    say!(out, "{:?} {}", b.v, b.n);
    assert_eq!(out, "[3, 4] 7");
}

#[test]
fn box_opt() {
    let mut out = String::new();
    struct M {
        e: Vec<u32>,
        m: Option<Box<T>>,
    }
    impl M {
        fn put(&mut self, i: usize, x: u32) -> bool {
            let old = std::mem::replace(&mut self.e[i], x);
            let p = old != 0 || self.m.as_mut().is_some_and(|m| std::mem::replace(&mut m.v[i], 0) != 0);
            if x == 0 {
                let m = self.m.get_or_insert_with(|| Box::new(T { v: vec![0; self.e.len()], n: 0 }));
                m.v[i] = 1;
            }
            p
        }
    }
    let mut m = M { e: vec![0, 0, 3], m: None };
    let r = [m.put(0, 0), m.put(0, 0), m.put(1, 5), m.put(2, 0), m.put(2, 4)];
    say!(out, "{r:?} {:?} {:?}", m.e, m.m.as_ref().map(|t| t.v.clone()));
    assert_eq!(out, "[false, true, false, true, true] [0, 5, 4] Some([1, 0, 0])");
}

#[test]
fn box_list() {
    let mut out = String::new();
    let mut v = vec![Box::new(T { v: vec![], n: 0 }), Box::new(T { v: vec![], n: 1 })];
    let mut i = 0;
    while i < 4 {
        v[i % 2].v.push(i as u32);
        v[i % 2].n += 1;
        i += 1;
    }
    for b in v.iter_mut() {
        b.n *= 2;
    }
    for b in &v {
        say!(out, "{:?} {}", b.v, b.n);
    }
    assert_eq!(out, "[0, 2] 4[1, 3] 6");
}

#[test]
fn box_early() {
    let mut out = String::new();
    fn f(b: &mut Box<T>, k: u32) -> Option<u32> {
        let v = &mut b.v;
        v.push(k);
        if k > 3 {
            return None;
        }
        let x = v.pop()?;
        v.push(x + 1);
        Some(x)
    }
    let mut b = Box::new(T { v: vec![], n: 0 });
    say!(out, "{:?} {:?} {:?} {}", f(&mut b, 1), f(&mut b, 8), b.v, b.n);
    assert_eq!(out, "Some(1) None [2, 8] 0");
}

#[test]
fn box_nested() {
    let mut out = String::new();
    let mut b = Box::new(U { t: Box::new(T { v: vec![1], n: 0 }), k: 1 });
    b.k += 1;
    let t = &mut b.t;
    t.n += 5;
    say!(out, "{:?} {} {}", b.t.v, b.t.n, b.k);
    assert_eq!(out, "[1] 5 2");
}

#[test]
fn box_nested2() {
    let mut out = String::new();
    let mut b = Box::new(U { t: Box::new(T { v: vec![1], n: 0 }), k: 1 });
    b.t.n += 5;
    say!(out, "{:?} {} {}", b.t.v, b.t.n, b.k);
    assert_eq!(out, "[1] 5 1");
}

#[test]
fn box_index() {
    let mut out = String::new();
    let mut b = Box::new(T { v: vec![1, 2, 3], n: 1 });
    let i = b.n as usize;
    b.v[i] += 10;
    let n = b.v.len();
    b.v[n - 1] = b.n;
    say!(out, "{:?} {}", b.v, b.n);
    assert_eq!(out, "[1, 12, 1] 1");
}

#[test]
fn box_order() {
    let mut out = String::new();
    let mut b = Box::new(T { v: vec![1, 2, 3], n: 1 });
    b.n = b.v[1] + b.n;
    b.v[0] += b.n;
    say!(out, "{:?} {}", b.v, b.n);
    assert_eq!(out, "[4, 2, 3] 3");
}

#[test]
fn atomic() {
    let mut out = String::new();
    let mut a = vec![AtomicU64::new(1), AtomicU64::new(2)];
    *a[1].get_mut() |= 8;
    let w = a[0].get_mut();
    *w += 1;
    *w += 1;
    let old = *w;
    say!(out, "{old} {} {}", a[0].load(Ordering::Relaxed), a[1].load(Ordering::Relaxed));
    assert_eq!(out, "3 3 10");
}

#[test]
fn atomic_struct() {
    let mut out = String::new();
    struct F {
        f: Vec<AtomicU64>,
        len: usize,
    }
    impl F {
        fn put(&mut self, p: usize) {
            let word = self.f[p / 64].get_mut();
            self.len += usize::from(*word >> (p % 64) & 1 == 0);
            *word |= 1 << (p % 64);
        }
        fn del(&mut self, p: usize) {
            *self.f[p / 64].get_mut() &= !(1 << (p % 64));
            self.len -= 1;
        }
    }
    let mut f = F { f: vec![AtomicU64::new(0), AtomicU64::new(0)], len: 0 };
    f.put(3);
    f.put(3);
    f.put(70);
    f.del(3);
    say!(out, "{} {} {}", f.len, f.f[0].load(Ordering::Relaxed), f.f[1].load(Ordering::Relaxed));
    assert_eq!(out, "1 0 64");
}

#[test]
fn split() {
    let mut out = String::new();
    let mut b = [0u8; 6];
    let mut r = &mut b[..];
    for (i, n) in [2usize, 0, 3].into_iter().enumerate() {
        r.split_off_mut(..n).unwrap().fill(i as u8 + 1);
    }
    say!(out, "{} {b:?}", r.len());
    assert_eq!(out, "1 [1, 1, 3, 3, 3, 0]");
}

#[test]
fn split_param() {
    let mut out = String::new();
    fn f(mut d: &mut [u8], p: &[Vec<u8>]) -> usize {
        for x in p {
            d.split_off_mut(..x.len()).unwrap().copy_from_slice(x);
        }
        d.len()
    }
    let mut b = [9u8; 6];
    let n = f(&mut b[1..], &[vec![1, 2], vec![], vec![3]]);
    say!(out, "{n} {b:?}");
    assert_eq!(out, "2 [9, 1, 2, 3, 9, 9]");
}

#[test]
fn split_none() {
    let mut out = String::new();
    let mut b = [1u8, 2, 3];
    let mut r = &mut b[..];
    if let Some(x) = r.split_off_mut(..4) {
        x[0] = 9;
    }
    if let Some(x) = r.split_off_mut(1..) {
        x[0] = 7;
    }
    let n = r.len();
    r[0] = 5;
    say!(out, "{n} {b:?}");
    assert_eq!(out, "1 [5, 7, 3]");
}

#[test]
fn split_ends() {
    let mut out = String::new();
    let mut b = [1u8, 2, 3, 4];
    let mut r = &mut b[..];
    *r.split_off_first_mut().unwrap() = 10;
    *r.split_off_last_mut().unwrap() = 40;
    r[0] += 1;
    let n = r.len();
    let x = r.split_off_mut(..5).is_none();
    say!(out, "{n} {x} {b:?}");
    assert_eq!(out, "2 true [10, 3, 3, 40]");
}

#[test]
fn split_empty() {
    let mut out = String::new();
    let mut b = [1u8];
    let mut r = &mut b[..];
    let mut c = 0;
    while let Some(x) = r.split_off_first_mut() {
        *x += 1;
        c += 1;
    }
    if r.split_off_last_mut().is_none() {
        c += 10;
    }
    say!(out, "{c} {b:?}");
    assert_eq!(out, "11 [2]");
}

#[test]
fn split_kept() {
    let mut out = String::new();
    let mut b = [0u8; 5];
    let mut r = &mut b[..];
    let x = r.split_off_mut(..2).unwrap();
    let y = r.split_off_mut(..2).unwrap();
    y[0] = 2;
    x[1] = 1;
    r[0] = 3;
    say!(out, "{b:?}");
    assert_eq!(out, "[0, 1, 2, 0, 3]");
}

#[test]
fn assign() {
    let mut out = String::new();
    let mut b = [0u8; 6];
    let mut r = &mut b[..];
    let mut k = 1;
    while !r.is_empty() {
        r[0] = k;
        let n = (k as usize).min(r.len());
        r = &mut r[n..];
        k += 1;
    }
    say!(out, "{b:?}");
    assert_eq!(out, "[1, 2, 0, 3, 0, 0]");
}

#[test]
fn assign_take() {
    let mut out = String::new();
    let mut b = [0u8; 6];
    let mut r = &mut b[1..];
    for k in 1..3u8 {
        let (a, c) = std::mem::take(&mut r).split_at_mut(2);
        a[0] = k;
        r = c;
    }
    r[0] = 9;
    say!(out, "{b:?}");
    assert_eq!(out, "[0, 1, 0, 2, 0, 9]");
}

#[test]
fn shadow() {
    let mut out = String::new();
    fn g(x: &mut [u8]) {
        x[0] += 1;
    }
    let mut b = [0u8; 4];
    let mut r = &mut b[..];
    g(r);
    r = &mut r[1..];
    g(r);
    {
        let s = &mut *r;
        s[1] = 5;
    }
    r = &mut r[1..];
    g(&mut r[1..]);
    say!(out, "{b:?}");
    assert_eq!(out, "[1, 1, 5, 1]");
}

#[test]
fn closure() {
    let mut out = String::new();
    let mut b = [0u8; 4];
    let mut r = &mut b[..];
    let mut put = |x: u8| *r.split_off_first_mut().unwrap() = x;
    put(3);
    put(4);
    say!(out, "{b:?}");
    assert_eq!(out, "[3, 4, 0, 0]");
}

#[test]
fn each() {
    let mut out = String::new();
    let mut b = [0u8; 4];
    let mut r = &mut b[..];
    [1u8, 2, 3].iter().for_each(|x| *r.split_off_first_mut().unwrap() = *x);
    say!(out, "{b:?}");
    assert_eq!(out, "[1, 2, 3, 0]");
}

#[test]
fn rest_field() {
    let mut out = String::new();
    let mut t = T { v: vec![0; 4], n: 0 };
    let mut r = &mut t.v[..];
    t.n = 3;
    r.split_off_mut(..1).unwrap()[0] = t.n;
    r[0] = 8;
    say!(out, "{t:?}");
    assert_eq!(out, "T { v: [3, 8, 0, 0], n: 3 }");
}

#[test]
fn split_panic2() {
    let mut out = String::new();
    let mut b = [0u8; 2];
    let mut r = &mut b[..];
    r = &mut r[1..];
    let x = r.split_off_mut(..2).is_none();
    r = &mut r[..0];
    say!(out, "{x} {} {b:?}", r.len());
    assert_eq!(out, "true 0 [0, 0]");
}

#[test]
fn assign_mid() {
    let mut out = String::new();
    let mut b = [0u8; 9];
    let mut r = &mut b[1..8];
    for i in 0..3u8 {
        r[0] = i + 1;
        let n = r.len();
        r = &mut r[1..n - 1];
    }
    say!(out, "{} {b:?}", r.len());
    assert_eq!(out, "1 [0, 1, 2, 3, 0, 0, 0, 0, 0]");
}

#[test]
fn box_arg2() {
    let mut out = String::new();
    fn f(a: u32, v: &mut Vec<u32>, c: u32) {
        v.push(a + c);
    }
    let mut b = Box::new(T { v: vec![4], n: 3 });
    f(b.n, &mut b.v, 7);
    f(b.v[0], &mut b.v, 1);
    let k = b.n;
    f(k, &mut b.v, k);
    say!(out, "{:?}", b.v);
    assert_eq!(out, "[4, 10, 5, 6]");
}

#[test]
fn box_len2() {
    let mut out = String::new();
    let mut b = Box::new(T { v: vec![4, 6], n: 3 });
    let at = b.v.len() - 1;
    b.v[at] += b.n;
    b.n += b.n;
    b.v[0] = b.v[1];
    let n = &mut b.n;
    *n += 1;
    let w = *n;
    b.v.push(w);
    say!(out, "{:?} {}", b.v, b.n);
    assert_eq!(out, "[9, 9, 7] 7");
}

#[test]
fn box_loop() {
    let mut out = String::new();
    let mut b = Box::new(T { v: vec![], n: 0 });
    for i in 0..5 {
        let n = &mut b.n;
        if i == 1 {
            continue;
        }
        *n += i;
        if i == 3 {
            break;
        }
    }
    while b.n < 9 {
        b.n += 2;
        b.v.push(1);
    }
    say!(out, "{:?} {}", b.v, b.n);
    assert_eq!(out, "[1, 1] 9");
}

#[test]
fn box_swap() {
    let mut out = String::new();
    let mut b = Box::new(T { v: vec![1], n: 0 });
    let mut w = vec![5];
    std::mem::swap(&mut b.v, &mut w);
    let old = std::mem::replace(&mut b.n, 8);
    let q = std::mem::take(&mut b.v);
    say!(out, "{:?} {} {old} {q:?} {w:?}", b.v, b.n);
    assert_eq!(out, "[] 8 0 [5] [1]");
}

#[test]
fn atomic_expr() {
    let mut out = String::new();
    let mut a = AtomicU64::new(3);
    let x = *a.get_mut() + 1;
    let y = *a.get_mut();
    std::mem::swap(a.get_mut(), &mut { 9 });
    say!(out, "{x} {y} {}", a.into_inner());
    assert_eq!(out, "4 3 9");
}

#[test]
fn in_match() {
    let mut out = String::new();
    let mut b = Box::new(T { v: vec![1, 2], n: 3 });
    let mut r = vec![];
    for k in 0..3 {
        r.push(match k {
            0 => std::mem::take(&mut b.n),
            1 => b.v.pop().unwrap_or(9),
            _ => 1,
        });
    }
    say!(out, "{r:?} {:?} {}", b.v, b.n);
    assert_eq!(out, "[3, 2, 1] [1] 0");
}

#[test]
fn in_some() {
    let mut out = String::new();
    struct M {
        m: Option<Box<T>>,
    }
    let mut m = M { m: Some(Box::new(T { v: vec![1, 2], n: 3 })) };
    let r = [
        m.m.as_mut().is_some_and(|m| m.v.pop() == Some(2)),
        m.m.as_mut().is_some_and(|m| {
            m.n += 1;
            m.v.pop() == Some(2)
        }),
    ];
    if let Some(t) = m.m.as_mut() {
        t.n *= 2;
        t.v.push(8);
    }
    if let Some(t) = &mut m.m {
        t.n += 1;
    }
    m.m.as_mut().unwrap().n += 1;
    let b = m.m.unwrap();
    say!(out, "{r:?} {:?} {}", b.v, b.n);
    assert_eq!(out, "[true, false] [8] 10");
}

#[test]
fn in_return() {
    let mut out = String::new();
    fn f(b: &mut Box<T>, k: u32) -> u32 {
        if k == 0 {
            return std::mem::replace(&mut b.n, 1);
        }
        b.n += k;
        std::mem::replace(&mut b.n, k)
    }
    let mut b = Box::new(T { v: vec![1, 2], n: 3 });
    let r = [f(&mut b, 0), f(&mut b, 4), f(&mut b, 0)];
    say!(out, "{r:?} {:?} {}", b.v, b.n);
    assert_eq!(out, "[3, 5, 4] [1, 2] 1");
}

#[test]
fn split_and() {
    let mut out = String::new();
    let mut b = [1u8, 2, 3, 4];
    let mut r = &mut b[..];
    let mut o = vec![];
    for c in [false, true, true] {
        o.push(
            c && r.split_off_first_mut().is_some_and(|x| {
                *x += 9;
                *x > 11
            }),
        );
    }
    say!(out, "{o:?} {} {b:?}", r.len());
    assert_eq!(out, "[false, false, false] 2 [10, 11, 3, 4]");
}

//! Lists that a loop or a kept iterator goes over while what found them changes. Rust finds them once.

use std::cell::{Cell, OnceCell};
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};

fn tick(c: &Cell<usize>) -> usize {
    c.set(c.get() + 1);
    c.get()
}

#[derive(Clone, Debug)]
struct P {
    v: Vec<i32>,
}
fn ps() -> Vec<P> {
    vec![P { v: vec![1, 2, 3] }, P { v: vec![4, 5] }, P { v: vec![] }]
}
fn each(v: &[i32], mut f: impl FnMut(i32)) {
    for x in v {
        f(*x);
    }
    for (i, x) in v.iter().enumerate().rev() {
        f(*x * i as i32);
    }
}

pub fn base_index() -> String {
    let v = vec![vec![1, 2], vec![3, 4]];
    let mut i = 0;
    let mut o = vec![];
    for x in v[i].iter() {
        i = 1;
        o.push(*x);
    }
    for x in &v[i] {
        i = 0;
        o.push(*x);
    }
    format!("{o:?}")
}

pub fn base_index_enum() -> String {
    let v = vec![vec![1, 2], vec![3, 4]];
    let mut i = 0;
    let mut o = vec![];
    for (k, x) in v[i].iter().enumerate() {
        i = 1;
        o.push(*x * k as i32);
    }
    for x in v[i].iter().rev() {
        i = 0;
        o.push(*x);
    }
    format!("{o:?}")
}

pub fn base_index_mut() -> String {
    let mut v = vec![vec![1, 2], vec![3, 4]];
    let mut i = 0;
    for x in v[i].iter_mut() {
        i = 1;
        *x += 10;
    }
    for x in &mut v[i] {
        i = 0;
        *x += 20;
    }
    format!("{v:?}")
}

pub fn base_ref() -> String {
    let a = [1, 2];
    let b = [3, 4, 5];
    let mut s = &a[..];
    let mut o = vec![];
    for x in s {
        s = &b;
        o.push(*x);
    }
    for x in s.iter().skip(1) {
        s = &a;
        o.push(*x);
    }
    for (i, x) in s.iter().enumerate() {
        s = &b[i..];
        o.push(*x + s[0]);
    }
    format!("{o:?}")
}

pub fn base_chunks() -> String {
    let a = [1, 2, 3, 4, 5];
    let b = [9, 9, 9];
    let mut s = &a[..];
    let mut n = 2;
    let mut o = vec![];
    for c in s.chunks(n) {
        s = &b;
        n = 1;
        o.push(c.to_vec());
    }
    for w in s.windows(n + 1) {
        s = &a;
        n = 2;
        o.push(w.to_vec());
    }
    format!("{o:?}")
}

pub fn base_text() -> String {
    let mut s = "abc";
    let mut o = String::new();
    for c in s.chars() {
        s = "zz";
        o.push(c);
    }
    for (i, c) in s.char_indices() {
        s = "qqqq";
        o.push(c);
        o += &i.to_string();
    }
    for b in s.bytes() {
        s = "x";
        o.push(b as char);
    }
    for p in "a,b,c".split(s.len() as u8 as char) {
        o += p;
    }
    format!("{o} {s}")
}

pub fn base_flat() -> String {
    let v = ps();
    let mut i = 0;
    let mut o = vec![];
    for x in v[i..].iter().flat_map(|p| p.v.iter()) {
        i = 2;
        o.push(*x + i as i32);
    }
    for p in v.iter().take(i) {
        i = 0;
        for x in &p.v {
            o.push(*x);
        }
    }
    format!("{o:?}")
}

pub fn args_skip() -> String {
    let v = [1, 2, 3, 4, 5, 6];
    let mut n = 2;
    let mut o = vec![];
    for x in v.iter().skip(n) {
        n = 0;
        o.push(*x);
    }
    for x in v.iter().step_by(n + 2) {
        n = 3;
        o.push(*x);
    }
    for x in v.iter().take(n) {
        n = 1;
        o.push(*x);
    }
    format!("{o:?}")
}

pub fn kept_take() -> String {
    let v = [1, 2, 3, 4];
    let mut n = 2;
    let it = v.iter().take(n);
    n = 9;
    let jt = v.iter().skip(n - 8);
    n = 0;
    let kt = v.iter().step_by(n + 3);
    n = 1;
    format!("{:?} {:?} {:?} {n}", it.collect::<Vec<_>>(), jt.collect::<Vec<_>>(), kt.collect::<Vec<_>>())
}

pub fn kept_base() -> String {
    let v = vec![vec![1, 2], vec![3, 4]];
    let mut i = 0;
    let it = v[i].iter();
    i = 1;
    let mut jt = v[i].iter();
    i = 0;
    let a = jt.next();
    let mut s = &v[0][..];
    let kt = s.iter().map(|x| x + 1);
    s = &v[1];
    format!("{:?} {a:?} {:?} {:?} {i} {s:?}", it.collect::<Vec<_>>(), jt.collect::<Vec<_>>(), kt.collect::<Vec<_>>())
}

pub fn kept_chunks() -> String {
    let v = [1, 2, 3, 4, 5];
    let mut n = 2;
    let it = v.chunks(n);
    n = 3;
    let jt = v.windows(n);
    n = 1;
    let mut kt = v[n..].chunks_exact(n + 1);
    n = 0;
    let a = kt.next();
    format!("{:?} {} {a:?} {:?} {n}", it.map(|c| c.len()).collect::<Vec<_>>(), jt.count(), kt.next())
}

pub fn kept_zip() -> String {
    let a = [1, 2, 3];
    let mut i = 0;
    let it = a[i..].iter().zip(&a[i + 1..]);
    i = 2;
    let jt = a[i..].iter().chain(&a[..i]);
    i = 0;
    format!("{:?} {:?} {i}", it.collect::<Vec<_>>(), jt.collect::<Vec<_>>())
}

pub fn kept_peek() -> String {
    let a = [1, 2, 3, 4];
    let mut n = 3;
    let mut it = a[..n].iter().peekable();
    n = 1;
    it.next();
    let p = it.peek().copied().copied();
    let mut e = a[n..].iter().enumerate();
    n = 0;
    e.next();
    format!("{p:?} {:?} {:?} {n}", it.count(), e.next())
}

pub fn inline_index() -> String {
    let v = vec![vec![1, 2], vec![3, 4]];
    let mut i = 0;
    let mut o = vec![];
    each(&v[i], |x| {
        i = 1;
        o.push(x);
    });
    each(&v[i], |x| {
        i = 0;
        o.push(x);
    });
    format!("{o:?}")
}

pub fn struct_change() -> String {
    struct S<'a> {
        a: &'a [i32],
        b: usize,
    }
    let d = [1, 2, 3];
    let e = [9];
    let mut s = S { a: &d, b: 1 };
    let mut o = vec![];
    for x in &s.a[s.b..] {
        s = S { a: &e, b: 0 };
        o.push(*x);
    }
    for x in s.a.iter().rev() {
        s.a = &d;
        o.push(*x);
    }
    let it = s.a.iter();
    s.a = &e;
    o.extend(it);
    format!("{o:?} {} {:?}", s.b, s.a)
}

pub fn iter_kept() -> String {
    let mut v = vec![1, 2, 3];
    let mut lo = 1;
    let it = v[lo..].iter().rev();
    lo = 0;
    let s: Vec<i32> = it.copied().collect();
    v.push(lo as i32);
    format!("{s:?} {v:?}")
}

/// Refused: Blood's `swap` would swap the lists.
pub fn swapped() -> String {
    let mut a = vec![1];
    let mut b = vec![2, 3];
    {
        let (mut x, mut y) = (&mut a, &mut b);
        std::mem::swap(&mut x, &mut y);
        x.push(9);
        y.clear();
    }
    format!("{a:?} {b:?}")
}

/// Refused: Rust evaluates one item more here than Blood would, or one less, by what uses the `zip`.
pub fn zipped() -> String {
    let mut t = vec![];
    let r: Vec<_> = (1..4)
        .map(|x| {
            t.push(x);
            x
        })
        .zip([7, 8])
        .collect();
    format!("{r:?} {t:?}")
}

pub fn cell_bounds() -> String {
    let n = Cell::new(2usize);
    let v = [1, 2, 3, 4, 5];
    let mut o = vec![];
    for x in &v[..n.get()] {
        n.set(5);
        o.push(*x);
    }
    for x in v[n.get() - 4..].iter().rev() {
        n.set(n.get() - 1);
        o.push(*x);
    }
    for (i, x) in v.iter().take(n.get() + 1).enumerate() {
        n.set(0);
        o.push(*x * i as i32);
    }
    let s = &v[n.get()..];
    n.set(3);
    let r = &v[n.get()];
    n.set(4);
    format!("{o:?} {s:?} {r}")
}

pub fn tick_index() -> String {
    let c = Cell::new(0);
    let v = [10, 20, 30, 40, 50, 60];
    let mut o = vec![];
    for x in &v[tick(&c)..tick(&c) + 2] {
        o.push(*x);
    }
    for x in v[tick(&c)..].iter().rev() {
        o.push(*x);
    }
    let s = &v[tick(&c)..];
    let t = v[tick(&c)] + v[c.get() - 5];
    format!("{o:?} {s:?} {t} {}", c.get())
}

pub fn tick_views() -> String {
    let c = Cell::new(0);
    let v = vec![vec![1], vec![2, 3], vec![4, 5, 6], vec![7]];
    let r = &v[tick(&c)];
    let a = r.len() + r[0] as usize + r.len();
    let q = v[tick(&c)].iter().sum::<i32>();
    let w: Vec<i32> = v[tick(&c)].iter().chain(&v[c.get() - 3]).copied().collect();
    format!("{a} {q} {w:?} {}", c.get())
}

pub fn tick_text() -> String {
    let c = Cell::new(0);
    let s = "abcdef";
    let t = &s[tick(&c)..];
    let u = &s[..tick(&c)];
    let mut o = String::new();
    for x in s[tick(&c)..].chars() {
        o.push(x);
    }
    for (i, x) in s[tick(&c)..].char_indices() {
        o.push(x);
        o += &i.to_string();
    }
    for p in s[tick(&c) - 5..].split('c') {
        o += p;
        o += "/";
    }
    format!("{t} {u} {o} {}", c.get())
}

pub fn tick_match() -> String {
    let c = Cell::new(0);
    let v = [Some(1), None, Some(3), Some(4)];
    let a = match v[tick(&c) - 1] {
        Some(x) if x > 1 => x,
        Some(x) => x + 10,
        None => 0,
    };
    let b = match &v[tick(&c)] {
        Some(x) if *x == 3 => *x * 2,
        Some(x) => *x,
        None => -1,
    };
    let d = if let Some(x) = v[tick(&c)] { x } else { 9 };
    format!("{a} {b} {d} {}", c.get())
}

pub fn tick_match_vec() -> String {
    let c = Cell::new(0);
    let v = vec![vec![1], vec![2, 3], vec![]];
    let a = match v[tick(&c)].as_slice() {
        [] => 0,
        [x] => *x,
        [x, y] => x * y,
        _ => 9,
    };
    let b = match &v[tick(&c)][..] {
        [.., x] => *x,
        [] => 77,
    };
    let d = match v[tick(&c) - 3].first() {
        Some(x) => x + v[0].len() as i32,
        None => 0,
    };
    format!("{a} {b} {d} {}", c.get())
}

pub fn tick_method() -> String {
    let c = Cell::new(0);
    let mut v = vec![vec![1], vec![2, 3], vec![4], vec![]];
    v[tick(&c)].push(8);
    v[tick(&c)].extend([5, 6]);
    v[tick(&c)].resize(tick(&c), 1);
    v[tick(&c) - 5].insert(0, 7);
    let k = v[tick(&c) - 5].len();
    v[tick(&c) - 6].truncate(k);
    v.swap(tick(&c) - 8, tick(&c) - 8);
    format!("{v:?} {k} {}", c.get())
}

pub fn tick_range() -> String {
    let c = Cell::new(0);
    let mut o = vec![];
    for i in tick(&c)..tick(&c) + 2 {
        o.push(i);
    }
    for i in (tick(&c)..=tick(&c)).rev() {
        o.push(i * 10);
    }
    for i in (0..tick(&c) * 3).step_by(tick(&c)) {
        o.push(i);
    }
    let r = tick(&c)..tick(&c) * 2;
    let n = r.len();
    let h = (tick(&c)..20).contains(&tick(&c));
    format!("{o:?} {r:?} {n} {h} {}", c.get())
}

pub fn cell_kept2() -> String {
    let n = Cell::new(1usize);
    let v = [1, 2, 3, 4, 5];
    let mut it = v[n.get()..].iter();
    n.set(3);
    let a = it.next();
    let jt = v.iter().skip(n.get()).map(|x| x + n.get() as i32);
    n.set(10);
    format!("{a:?} {:?} {:?}", it.collect::<Vec<_>>(), jt.collect::<Vec<_>>())
}

pub fn atomic_index() -> String {
    let n = AtomicUsize::new(0);
    let v = [1, 2, 3, 4, 5, 6];
    let mut o = vec![];
    for x in &v[n.fetch_add(2, Relaxed)..n.fetch_add(1, Relaxed) + 1] {
        o.push(*x);
    }
    for x in v[n.load(Relaxed)..].iter().rev() {
        n.store(0, Relaxed);
        o.push(*x);
    }
    let r = &v[n.fetch_add(1, Relaxed)];
    let s = &v[n.load(Relaxed)..];
    n.store(5, Relaxed);
    format!("{o:?} {r} {s:?}")
}

pub fn once_views() -> String {
    let c: OnceCell<Vec<i32>> = OnceCell::new();
    let n = Cell::new(0);
    let get = || {
        c.get_or_init(|| {
            n.set(n.get() + 1);
            vec![1, 2, 3]
        })
    };
    let mut o = vec![];
    for x in &get()[1..] {
        o.push(*x);
    }
    for x in get().iter().rev() {
        o.push(*x);
    }
    format!("{o:?} {} {}", n.get(), get().len())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn base_index_is() {
        assert_eq!(base_index(), "[1, 2, 3, 4]");
    }

    #[test]
    fn base_index_enum_is() {
        assert_eq!(base_index_enum(), "[0, 2, 4, 3]");
    }

    #[test]
    fn base_index_mut_is() {
        assert_eq!(base_index_mut(), "[[11, 12], [23, 24]]");
    }

    #[test]
    fn base_ref_is() {
        assert_eq!(base_ref(), "[1, 2, 4, 5, 4, 6]");
    }

    #[test]
    fn base_chunks_is() {
        assert_eq!(base_chunks(), "[[1, 2], [3, 4], [5], [9, 9], [9, 9]]");
    }

    #[test]
    fn base_text_is() {
        assert_eq!(base_text(), "abcz0z1qqqqa,b,c x");
    }

    #[test]
    fn base_flat_is() {
        assert_eq!(base_flat(), "[3, 4, 5, 6, 7, 1, 2, 3, 4, 5]");
    }

    #[test]
    fn args_skip_is() {
        assert_eq!(args_skip(), "[3, 4, 5, 6, 1, 3, 5, 1, 2, 3]");
    }

    #[test]
    fn kept_take_is() {
        assert_eq!(kept_take(), "[1, 2] [2, 3, 4] [1, 4] 1");
    }

    #[test]
    fn kept_base_is() {
        assert_eq!(kept_base(), "[1, 2] Some(3) [4] [2, 3] 0 [3, 4]");
    }

    #[test]
    fn kept_chunks_is() {
        assert_eq!(kept_chunks(), "[2, 2, 1] 3 Some([2, 3]) Some([4, 5]) 0");
    }

    #[test]
    fn kept_zip_is() {
        assert_eq!(kept_zip(), "[(1, 2), (2, 3)] [3, 1, 2] 0");
    }

    #[test]
    fn kept_peek_is() {
        assert_eq!(kept_peek(), "Some(2) 2 Some((1, 3)) 0");
    }

    #[test]
    fn inline_index_is() {
        assert_eq!(inline_index(), "[1, 2, 2, 0, 3, 4, 4, 0]");
    }

    #[test]
    fn struct_change_is() {
        assert_eq!(struct_change(), "[2, 3, 9, 1, 2, 3] 0 [9]");
    }

    #[test]
    fn iter_kept_is() {
        assert_eq!(iter_kept(), "[3, 2] [1, 2, 3, 0]");
    }

    #[test]
    fn cell_bounds_is() {
        assert_eq!(cell_bounds(), "[1, 2, 5, 4, 3, 2, 0, 2] [1, 2, 3, 4, 5] 4");
    }

    #[test]
    fn tick_index_is() {
        assert_eq!(tick_index(), "[20, 30, 40, 60, 50, 40] [50, 60] 70 5");
    }

    #[test]
    fn tick_views_is() {
        assert_eq!(tick_views(), "6 15 [7, 1] 3");
    }

    #[test]
    fn tick_text_is() {
        assert_eq!(tick_text(), "bcdef ab defe0f1ab/def/ 5");
    }

    #[test]
    fn tick_match_is() {
        assert_eq!(tick_match(), "11 6 4 3");
    }

    #[test]
    fn tick_match_vec_is() {
        assert_eq!(tick_match_vec(), "6 77 2 3");
    }

    #[test]
    fn tick_method_is() {
        assert_eq!(tick_method(), "[[2, 3, 8], [7, 1], [4, 5, 6], [1, 1, 1, 1]] 3 9");
    }

    #[test]
    fn tick_range_is() {
        assert_eq!(tick_range(), "[1, 2, 3, 40, 30, 0, 6, 12] 7..16 9 true 10");
    }

    #[test]
    fn cell_kept2_is() {
        assert_eq!(cell_kept2(), "Some(2) [3, 4, 5] [14, 15]");
    }

    #[test]
    fn atomic_index_is() {
        assert_eq!(atomic_index(), "[1, 2, 3, 6, 5, 4] 1 [2, 3, 4, 5, 6]");
    }

    #[test]
    fn once_views_is() {
        assert_eq!(once_views(), "[2, 3, 3, 2, 1] 1 3");
    }
}

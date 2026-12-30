//! A `&mut` into an enum that a function finds, and how long a `&mut` lasts.

macro_rules! say { ($o:expr, $($t:tt)*) => { $o.push_str(&format!($($t)*)) } }

#[derive(Debug, Clone, PartialEq, Default)]
pub struct L {
    n: u32,
    v: Vec<u32>,
}

#[derive(Debug, Clone, PartialEq)]
pub enum E {
    A(Vec<u32>),
    B(Vec<Option<L>>),
    C { l: L, k: u32 },
    D,
}

#[derive(Debug, Clone, PartialEq, Default)]
pub struct St {
    n: u32,
}

impl E {
    fn at(&mut self, i: usize) -> Option<&mut u32> {
        match self {
            E::A(v) => v.get_mut(i).filter(|n| **n != 9),
            E::B(v) => Some(&mut v.get_mut(i)?.as_mut()?.n),
            E::C { l, k } => {
                if i == 0 {
                    Some(k)
                } else {
                    l.v.get_mut(i - 1)
                }
            }
            E::D => None,
        }
    }
    fn l(&mut self, i: usize) -> Option<&mut Option<L>> {
        match self {
            E::B(v) => v.get_mut(i),
            _ => None,
        }
    }
    fn key(&mut self, i: &usize) -> Option<&mut u32> {
        match self {
            E::A(v) => v.get_mut(*i),
            _ => None,
        }
    }
}

struct W {
    e: E,
    i: usize,
    all: Vec<E>,
}

impl W {
    fn cur(&mut self) -> Option<&mut u32> {
        self.e.at(self.i)
    }
    fn nth(&mut self, j: usize) -> Option<&mut u32> {
        self.all.get_mut(j)?.at(self.i)
    }
}

fn a() -> E {
    E::A(vec![1, 9, 3])
}

fn b() -> E {
    E::B(vec![None, Some(L { n: 4, v: vec![5] })])
}

fn c() -> E {
    E::C { l: L { n: 1, v: vec![2, 3] }, k: 7 }
}

#[test]
fn writes() {
    let mut out = String::new();
    let mut e = a();
    *e.at(0).unwrap() += 5;
    if let Some(n) = e.at(1) {
        *n = 0;
    }
    if let Some(n) = e.at(2) {
        *n += 1;
    }
    say!(out, "{e:?}");
    assert_eq!(out, "A([6, 9, 4])");
}

#[test]
fn nested() {
    let mut out = String::new();
    let mut e = b();
    if let Some(n) = e.at(1) {
        *n += 1;
        if *n > 4 {
            *n *= 2;
        }
    }
    say!(out, "{e:?} {}", e.at(0).is_none());
    assert_eq!(out, "B([None, Some(L { n: 10, v: [5] })]) true");
}

#[test]
fn named() {
    let mut out = String::new();
    let mut e = c();
    *e.at(0).unwrap() += 1;
    *e.at(2).unwrap() += 1;
    say!(out, "{e:?}");
    assert_eq!(out, "C { l: L { n: 1, v: [2, 4] }, k: 8 }");
}

#[test]
fn keep() {
    let mut out = String::new();
    let mut e = c();
    let n = e.at(1).unwrap();
    *n += 1;
    *n += 1;
    let m = *n;
    say!(out, "{m} {e:?}");
    assert_eq!(out, "4 C { l: L { n: 1, v: [4, 3] }, k: 7 }");
}

#[test]
fn key_changes() {
    let mut out = String::new();
    let mut e = c();
    let mut i = 1;
    let n = e.at(i).unwrap();
    i += 1;
    *n = 50;
    say!(out, "{i} {e:?}");
    assert_eq!(out, "2 C { l: L { n: 1, v: [50, 3] }, k: 7 }");
}

#[test]
fn early() {
    let mut out = String::new();
    fn f(e: &mut E) -> Option<u32> {
        let n = e.at(0)?;
        *n += 1;
        let m = n.checked_sub(5)?;
        *n = m;
        Some(m)
    }
    for mut e in [a(), b(), c(), E::D] {
        say!(out, "{:?} {e:?}", f(&mut e));
    }
    assert_eq!(
        out,
        "None A([2, 9, 3])None B([None, Some(L { n: 4, v: [5] })])Some(3) C { l: L { n: 1, v: [2, 3] }, k: 3 }None D"
    );
}

#[test]
fn loop_() {
    let mut out = String::new();
    let mut e = c();
    for i in 0..5 {
        let Some(n) = e.at(i) else { continue };
        if *n == 3 {
            *n = 30;
            break;
        }
        *n += 1;
    }
    say!(out, "{e:?}");
    assert_eq!(out, "C { l: L { n: 1, v: [3, 30] }, k: 8 }");
}

#[test]
fn errors() {
    let mut out = String::new();
    fn f(e: &mut E) -> Result<(), String> {
        let n = e.at(0).ok_or_else(|| "no".to_string())?;
        *n += 1;
        if *n == 8 {
            return Err("8".into());
        }
        *n += 1;
        Ok(())
    }
    for mut e in [a(), b(), c(), E::D] {
        say!(out, "{:?} {e:?}", f(&mut e));
    }
    assert_eq!(
        out,
        "Ok(()) A([3, 9, 3])Err(\"no\") B([None, Some(L { n: 4, v: [5] })])Err(\"8\") C { l: L { n: 1, v: [2, 3] }, k: 8 }Err(\"no\") D"
    );
}

#[test]
fn replaces() {
    let mut out = String::new();
    let mut e = c();
    let old = std::mem::replace(e.at(0).unwrap(), 3);
    let t = std::mem::take(e.at(1).unwrap());
    say!(out, "{old} {t} {e:?}");
    assert_eq!(out, "7 2 C { l: L { n: 1, v: [0, 3] }, k: 3 }");
}

#[test]
fn swaps_two() {
    let mut out = String::new();
    let mut e = c();
    let mut f = a();
    std::mem::swap(e.at(0).unwrap(), f.at(0).unwrap());
    say!(out, "{e:?} {f:?}");
    assert_eq!(out, "C { l: L { n: 1, v: [2, 3] }, k: 1 } A([7, 9, 3])");
}

#[test]
fn payload_item() {
    let mut out = String::new();
    let mut e = b();
    *e.l(0).unwrap() = Some(L::default());
    e.l(1).unwrap().as_mut().unwrap().v.push(1);
    let t = e.l(1).unwrap().take();
    say!(out, "{t:?} {e:?}");
    assert_eq!(out, "Some(L { n: 4, v: [5, 1] }) B([Some(L { n: 0, v: [] }), None])");
}

#[test]
fn payload_error() {
    let mut out = String::new();
    fn f(e: &mut E) -> Option<()> {
        let l = e.l(1)?;
        *l = None;
        let l = e.l(5)?;
        *l = None;
        Some(())
    }
    for mut e in [a(), b(), c()] {
        say!(out, "{:?} {e:?}", f(&mut e));
    }
    assert_eq!(out, "None A([1, 9, 3])None B([None, None])None C { l: L { n: 1, v: [2, 3] }, k: 7 }");
}

#[test]
fn borrowed_key() {
    let mut out = String::new();
    let mut e = a();
    let mut i = 0;
    *e.key(&i).unwrap() += 1;
    let n = e.key(&i).unwrap();
    *n += 1;
    i += 1;
    say!(out, "{i} {e:?}");
    assert_eq!(out, "1 A([3, 9, 3])");
}

#[test]
fn field() {
    let mut out = String::new();
    let mut w = W { e: c(), i: 1, all: vec![a(), c()] };
    *w.cur().unwrap() += 1;
    let n = w.nth(1).unwrap();
    *n += 1;
    w.i = 2;
    say!(out, "{:?} {:?}", w.e, w.all);
    assert_eq!(out, "C { l: L { n: 1, v: [3, 3] }, k: 7 } [A([1, 9, 3]), C { l: L { n: 1, v: [3, 3] }, k: 7 }]");
}

#[test]
fn deep() {
    let mut out = String::new();
    let mut w = W { e: b(), i: 1, all: vec![a(), b()] };
    if let Some(n) = w.nth(1) {
        *n += 1;
    }
    *w.cur().unwrap() = 0;
    let none = w.nth(7).is_none();
    say!(out, "{:?} {:?} {none}", w.e, w.all);
    assert_eq!(out, "B([None, Some(L { n: 0, v: [5] })]) [A([1, 9, 3]), B([None, Some(L { n: 5, v: [5] })])] true");
}

#[test]
fn loan_loop() {
    let mut out = String::new();
    let mut e = c();
    for i in 0..3 {
        let n = e.at(i).unwrap();
        *n += 1;
        let k = *n;
        *e.at(0).unwrap() += 1;
        if k == 3 {
            break;
        }
    }
    say!(out, "{e:?}");
    assert_eq!(out, "C { l: L { n: 1, v: [3, 3] }, k: 10 }");
}

#[test]
fn loan_ref() {
    let mut out = String::new();
    let mut e = c();
    let n = e.at(1).unwrap();
    let r = &*n;
    let s = r;
    say!(out, "{s}");
    let n = e.at(1).unwrap();
    *n += 1;
    say!(out, "{e:?}");
    assert_eq!(out, "2C { l: L { n: 1, v: [3, 3] }, k: 7 }");
}

#[test]
fn loan_struct() {
    let mut out = String::new();
    struct H<'a> {
        l: &'a L,
    }
    let mut o = Some(L { n: 1, v: vec![3] });
    let k = o.as_mut().unwrap();
    k.n = 4;
    let h = H { l: &*k };
    say!(out, "{:?}", h.l);
    o.as_mut().unwrap().n += 1;
    say!(out, "{o:?}");
    assert_eq!(out, "L { n: 4, v: [3] }Some(L { n: 5, v: [3] })");
}

#[test]
fn loan_iter() {
    let mut out = String::new();
    let mut o = Some(L { n: 1, v: vec![3, 4] });
    let k = o.as_mut().unwrap();
    let it = k.v.iter();
    let s: u32 = it.sum();
    o = None;
    say!(out, "{s} {o:?}");
    assert_eq!(out, "7 None");
}

#[test]
fn loan_shadow() {
    let mut out = String::new();
    let mut o = Some(L { n: 1, v: vec![3] });
    let k = o.as_mut().unwrap();
    k.n += 1;
    let k = k.n + 1;
    o.as_mut().unwrap().n += k;
    say!(out, "{o:?}");
    assert_eq!(out, "Some(L { n: 5, v: [3] })");
}

#[test]
fn loan_return() {
    let mut out = String::new();
    fn f(o: &mut Option<L>) -> u32 {
        let k = o.as_mut().unwrap();
        k.n += 1;
        if k.n > 1 {
            return k.n;
        }
        k.v.push(1);
        let z = k.n;
        o.as_ref().unwrap().v.len() as u32 + z
    }
    let mut o = Some(L { n: 1, v: vec![3] });
    let mut p = Some(L::default());
    say!(out, "{} {} {o:?} {p:?}", f(&mut o), f(&mut p));
    assert_eq!(out, "2 2 Some(L { n: 2, v: [3] }) Some(L { n: 1, v: [1] })");
}

#[test]
fn loan_two() {
    let mut out = String::new();
    let mut o = Some(L { n: 1, v: vec![3] });
    let mut p = Some(L::default());
    let k = o.as_mut().unwrap();
    let q = p.as_mut().unwrap();
    std::mem::swap(&mut k.v, &mut q.v);
    say!(out, "{p:?}");
    k.n = 5;
    say!(out, "{o:?}");
    assert_eq!(out, "Some(L { n: 0, v: [3] })Some(L { n: 5, v: [] })");
}

#[test]
fn index_() {
    let mut out = String::new();
    let mut v = vec![a(), c()];
    let mut j = 1;
    let n = v[j].at(0).unwrap();
    j = 0;
    *n = 77;
    say!(out, "{j} {v:?}");
    assert_eq!(out, "0 [A([1, 9, 3]), C { l: L { n: 1, v: [2, 3] }, k: 77 }]");
}

#[test]
fn index_later() {
    let mut out = String::new();
    let mut v = vec![a(), c()];
    let mut j = 1;
    if let Some(n) = v[j].at(0) {
        *n += 1;
        j -= 1;
        *n += 1;
    }
    say!(out, "{j} {v:?}");
    assert_eq!(out, "0 [A([1, 9, 3]), C { l: L { n: 1, v: [2, 3] }, k: 9 }]");
}

#[test]
fn let_plain() {
    let mut out = String::new();
    let mut o = Some(St { n: 1 });
    let k = std::mem::replace(o.as_mut().unwrap(), St { n: 2 });
    o.as_mut().unwrap().n += 1;
    say!(out, "{k:?} {o:?}");
    assert_eq!(out, "St { n: 1 } Some(St { n: 3 })");
}

#[test]
fn let_ref() {
    let mut out = String::new();
    let mut o = Some(St { n: 1 });
    let k = o.as_mut().unwrap();
    k.n += 1;
    k.n += 1;
    say!(out, "{o:?}");
    assert_eq!(out, "Some(St { n: 3 })");
}

#[test]
fn let_pair() {
    let mut out = String::new();
    let mut o = Some((1, St { n: 1 }));
    let (p, q) = o.as_mut().unwrap();
    *p += 1;
    q.n += 1;
    say!(out, "{o:?}");
    assert_eq!(out, "Some((2, St { n: 2 }))");
}

#[test]
fn let_n() {
    let mut out = String::new();
    let mut o = Some(St { n: 1 });
    let n = o.as_mut().unwrap().n;
    o.as_mut().unwrap().n = 9;
    say!(out, "{n} {o:?}");
    assert_eq!(out, "1 Some(St { n: 9 })");
}

#[test]
fn let_closure() {
    let mut out = String::new();
    let mut o = Some(St { n: 1 });
    let k = o.as_mut().unwrap();
    let mut f = || k.n += 1;
    f();
    f();
    say!(out, "{o:?}");
    assert_eq!(out, "Some(St { n: 3 })");
}

#[test]
fn read_only() {
    let mut out = String::new();
    let mut e = c();
    if let E::C { l, k } = &mut e {
        let s = l.v.len() as u32 + *k;
        e = E::A(vec![s]);
    }
    say!(out, "{e:?}");
    assert_eq!(out, "A([9])");
}

#[test]
fn read_then_set() {
    let mut out = String::new();
    let mut e = a();
    if let E::A(v) = &mut e {
        let w = v.clone();
        e = E::B(vec![None; w.len()]);
    }
    say!(out, "{e:?}");
    assert_eq!(out, "B([None, None, None])");
}

#[test]
fn read_closure() {
    let mut out = String::new();
    let mut e = a();
    if let E::A(v) = &mut e {
        let mut f = || v.push(4);
        f();
    }
    say!(out, "{e:?}");
    assert_eq!(out, "A([1, 9, 3, 4])");
}

#[test]
fn read_pass() {
    let mut out = String::new();
    fn g(v: &mut Vec<u32>) {
        v.push(1)
    }
    let mut e = a();
    if let E::A(v) = &mut e {
        say!(out, "{}", v.len());
        g(v);
    }
    say!(out, "{e:?}");
    assert_eq!(out, "3A([1, 9, 3, 1])");
}

#[test]
fn read_match() {
    let mut out = String::new();
    let mut e = c();
    let s = match &mut e {
        E::A(v) => v.len(),
        E::C { l, .. } => l.v.len() + 1,
        _ => 0,
    };
    say!(out, "{s} {e:?}");
    assert_eq!(out, "3 C { l: L { n: 1, v: [2, 3] }, k: 7 }");
}

#[test]
fn read_index() {
    let mut out = String::new();
    let mut e = a();
    if let E::A(v) = &mut e {
        let n = v[0];
        v[1] = n;
    }
    say!(out, "{e:?}");
    assert_eq!(out, "A([1, 1, 3])");
}

#[test]
fn rebind() {
    let mut out = String::new();
    let mut e = a();
    if let E::A(v) = &mut e {
        let w = v;
        w.push(3);
    }
    say!(out, "{e:?}");
    assert_eq!(out, "A([1, 9, 3, 3])");
}

#[test]
fn tuple_ref() {
    let mut out = String::new();
    let v = vec![(1u32, vec![2u32]), (3, vec![])];
    if let Some((n, w)) = v.first() {
        say!(out, "{n} {w:?}");
    }
    for x in 0..3 {
        match v.get(x) {
            Some((1, w)) => say!(out, "one {w:?}"),
            Some((n, _)) if *n > 2 => say!(out, "{n}"),
            Some(_) => say!(out, "x"),
            None => say!(out, "none"),
        }
    }
    assert_eq!(out, "1 [2]one [2]3none");
}

/// A place in a list by an index that may be there.
pub fn make_room(regions: &mut Vec<(u64, u64)>, name: u64, size: u64) -> (u64, bool) {
    let at = regions.iter().position(|r| r.0 == name);
    if let Some(region) = at.map(|i| &mut regions[i])
        && region.1 >= size
    {
        region.1 = size;
        return (region.0, false);
    }
    at.map(|i| regions.remove(i));
    regions.push((name, size));
    (name, true)
}
#[test]
fn by_an_index() {
    let mut regions = vec![(1, 10), (2, 20)];
    assert_eq!(make_room(&mut regions, 2, 5), (2, false));
    assert_eq!(regions, [(1, 10), (2, 5)]);
    assert_eq!(make_room(&mut regions, 1, 11), (1, true));
    assert_eq!(make_room(&mut regions, 3, 1), (3, true));
    assert_eq!(regions, [(2, 5), (1, 11), (3, 1)]);
}

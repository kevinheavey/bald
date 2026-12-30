use std::cell::{Cell, RefCell};
#[derive(Clone, Debug)] pub struct N { name: [u8; 16], len: usize, v: Vec<u32> } fn ns() -> Vec<N> { (0..5u8).map(|i| N { name: std::array::from_fn(|k| k as u8 + i * 10), len: i as usize, v: vec![1] }).collect() }
fn f1<'a>(l: &'a [N], mut i: usize) -> Option<&'a [u8]> { let name = &l[i].name; i += 1; if i > 4 { None } else { Some(&name[..i]) } }
fn f2<'a>(l: &'a [N], n: &Cell<usize>) -> Option<&'a [u8]> { let mut i = 0; while i < l.len() { let name = &l[i].name; i += 2; if name[0] >= 10 { return Some(&name[..i]); } n.set(n.get() + name[1] as usize); } None }
fn f3<'a>(mut l: &'a [N], i: usize) -> Option<&'a [u8]> { let name = &l[i].name; l = &l[1..]; if l[i].len > 9 { None } else { Some(&name[..2]) } }
fn f4<'a>(l: &'a [N], i: usize) -> Vec<&'a [u8]> { let mut o = vec![]; let mut p = &l[i]; let name = &p.name; p = &l[0]; o.push(&name[..3]); let name = &p.name; o.push(&name[1..2]); o }
fn f5<'a>(l: &'a [N], n: &mut usize) -> Option<&'a [u8]> { let name = &l[*n].name; *n += 1; Some(&name[..*n]) }
struct C<'a> { l: &'a [N], at: usize } impl<'a> C<'a> { fn next(&mut self) -> Option<&'a [u8]> { if self.at >= self.l.len() { return None; } let name = &self.l[self.at].name; self.at += 1; Some(&name[..self.l[self.at - 1].len]) } fn two(&mut self) -> Option<(&'a [u8], u8)> { let n = self.l.get(self.at)?; let name = &n.name; self.at += 1; let m = &self.l[self.at].name; self.at += 1; Some((&name[..1], m[0])) } }
pub fn c_1() -> String { let l = ns(); format!("{:?} {:?}", f1(&l, 1), f1(&l, 4)) }
pub fn c_2() -> String { let l = ns(); let n = Cell::new(0); format!("{:?} {}", f2(&l, &n), n.get()) }
pub fn c_3() -> String { let l = ns(); format!("{:?}", f3(&l, 1)) }
pub fn c_4() -> String { let l = ns(); format!("{:?}", f4(&l, 3)) }
pub fn c_5() -> String { let l = ns(); let mut n = 1; let a = f5(&l, &mut n); format!("{a:?} {n}") }
pub fn c_6() -> String { let l = ns(); let mut c = C { l: &l, at: 1 }; let a = c.next(); let b = c.next(); format!("{a:?} {b:?} {}", c.at) }
pub fn c_7() -> String { let l = ns(); let mut c = C { l: &l, at: 1 }; let a = c.two(); format!("{a:?} {}", c.at) }
pub struct K { c: Cell<u32>, r: RefCell<Vec<u32>> } pub struct H { a: [K; 2], n: Cell<usize> } impl H { fn k(&self) -> &K { self.n.set(self.n.get() + 1); &self.a[self.n.get() % 2] } }
fn hit(h: &H, x: u32) -> u32 { h.n.set(h.n.get() * 3 + 1); x + h.n.get() as u32 } fn tk(a: u32, c: &Cell<u32>, b: u32) -> u32 { c.set(c.get() + a); a * 100 + b * 10 + c.get() } fn h() -> H { H { a: [K { c: Cell::new(1), r: RefCell::new(vec![1]) }, K { c: Cell::new(5), r: RefCell::new(vec![2, 3]) }], n: Cell::new(0) } } fn tr(a: u32, r: &RefCell<Vec<u32>>, b: usize) -> usize { r.borrow_mut().push(a); r.borrow().len() * 10 + b }
pub fn c_8() -> String { let h = h(); let t = tk(hit(&h, 1), &h.k().c, hit(&h, 2)); format!("{t} {} {} {}", h.n.get(), h.a[0].c.get(), h.a[1].c.get()) }
pub fn c_9() -> String { let h = h(); let t = tk(1, &h.k().c, h.k().c.get()); format!("{t} {} {} {}", h.n.get(), h.a[0].c.get(), h.a[1].c.get()) }
pub fn c_10() -> String { let h = h(); let t = tr(h.n.get() as u32, &h.k().r, h.n.get()) + tr(hit(&h, 3), &h.k().r, h.n.get()); format!("{t} {} {:?} {:?}", h.n.get(), h.a[0].r.borrow(), h.a[1].r.borrow()) }
pub fn c_11() -> String { let h = h(); let mut t = 0; for i in 0..3 { t += tk(i, &h.k().c, i); if h.k().c.get() > 5 { h.k().r.borrow_mut().push(t); } } format!("{t} {} {:?} {:?}", h.n.get(), h.a[0].r.borrow(), h.a[1].r.borrow()) }
fn st(s: &N) -> Option<&'static str> { if s.len > 2 { Some("big") } else { None } } fn pick(l: &[N], i: usize) -> Option<&'static str> { let n = l[i].clone(); let r = st(&n); r.or_else(|| st(&l[i + 1])) }
pub fn c_12() -> String { let l = ns(); format!("{:?} {:?} {:?}", pick(&l, 0), pick(&l, 2), pick(&l, 3)) }

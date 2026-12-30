use std::{cell::*, collections::*};
fn n(a: &Cell<u64>, k: i32) -> i32 { a.set(a.get().wrapping_mul(131).wrapping_add(k as u64)); k }
pub trait T { fn a(&self) -> i32; fn b(&self, k: i32) -> i32 { self.a() * 10 + k } fn c<'a>(&'a self, s: &'a str) -> &'a str { &s[1..] } fn d(&self) -> Option<&[i32]> { None } fn e(&self, g: &Cell<u64>) -> Result<i32, String>; }
pub struct A(i32); pub struct B { v: Vec<i32>, s: String }
impl T for A { fn a(&self) -> i32 { self.0 } fn e(&self, g: &Cell<u64>) -> Result<i32, String> { n(g, self.0); if self.0 > 3 { Err(format!("e{}", self.0)) } else { Ok(self.0) } } }
impl T for B { fn a(&self) -> i32 { self.v.iter().sum() } fn b(&self, k: i32) -> i32 { k - self.a() } fn c<'a>(&'a self, _: &'a str) -> &'a str { &self.s } fn d(&self) -> Option<&[i32]> { self.v.get(1..) } fn e(&self, g: &Cell<u64>) -> Result<i32, String> { Ok(n(g, self.v[0])) } }
impl T for &A { fn a(&self) -> i32 { self.0 + 100 } fn e(&self, _: &Cell<u64>) -> Result<i32, String> { Ok(0) } }
fn b() -> B { B { v: vec![1, 2, 3], s: "bs".into() } }
fn all(x: &[&dyn T], g: &Cell<u64>) -> Result<Vec<i32>, String> { x.iter().map(|t| { n(g, 50); t.e(g) }).collect() }
fn sum(x: &[&dyn T], g: &Cell<u64>) -> Result<i32, String> { let mut s = 0; for t in x { s += t.e(g)?; n(g, s); } Ok(s) }
pub fn c_1() -> String { let (x, y) = (A(2), b()); let l: [&dyn T; 3] = [&x, &y, &x]; format!("{:?}", l.iter().map(|t| (t.a(), t.b(3), t.c("xyz"), t.d())).collect::<Vec<_>>()) }
pub fn c_2() -> String { let g = Cell::new(0); let (x, y, z) = (A(2), b(), A(5)); format!("{:?} {:?} {}", all(&[&x, &z, &y], &g), all(&[&x, &y], &g), g.get()) }
pub fn c_3() -> String { let g = Cell::new(0); let (x, y, z) = (A(2), b(), A(5)); format!("{:?} {:?} {}", sum(&[&x, &z, &y], &g), sum(&[&x, &y], &g), g.get()) }
fn pick<'a>(k: i32, x: &'a A, y: &'a B) -> &'a dyn T { if k > 2 { x } else { y } }
pub fn c_4() -> String { let (x, y) = (A(2), b()); format!("{} {}", pick(1, &x, &y).b(1), pick(3, &x, &y).b(1)) }
fn opt<'a>(k: i32, x: &'a A, y: &'a B) -> Option<&'a dyn T> { match k { 0 => None, 1 => Some(x), _ => Some(y) } }
pub fn c_5() -> String { let (x, y) = (A(2), b()); (0..3).map(|k| opt(k, &x, &y).map_or(-1, |t| t.a())).map(|v| v.to_string()).collect::<Vec<_>>().join(",") }
fn call(f: &dyn Fn(i32) -> i32, g: &Cell<u64>) -> i32 { let a = f(1); n(g, 9); a + f(a) }
pub fn c_6() -> String { let g = Cell::new(0); let k = 4; let r = call(&|x| n(&g, x + k), &g); let s = call(&|x| x * 2, &g); format!("{r} {s} {}", g.get()) }
fn cm(f: &mut dyn FnMut(i32), v: &[i32]) { for x in v { if *x == 3 { return; } f(*x); } f(100); }
pub fn c_7() -> String { let mut o = vec![]; cm(&mut |x| o.push(x), &[1, 2]); cm(&mut |x| o.push(-x), &[1, 3, 2]); format!("{o:?}") }
fn rec(f: &mut dyn FnMut(i32) -> bool, k: i32) -> i32 { if k == 0 || !f(k) { return k; } rec(f, k - 1) }
pub fn c_8() -> String { let mut o = vec![]; let r = rec(&mut |x| { o.push(x); x > 2 }, 5); let q = rec(&mut |x| { o.push(x); true }, 2); format!("{r} {q} {o:?}") }
fn itd<'a>(k: i32, v: &'a [i32]) -> Box<dyn Iterator<Item = i32> + 'a> { if k > 1 { Box::new(v.iter().copied()) } else { Box::new(v.iter().rev().map(|x| x * 2)) } }
pub fn c_9() -> String { let v = [1, 2, 3]; let a: Vec<i32> = itd(1, &v).collect(); let b: i32 = itd(2, &v).sum(); let mut c = itd(1, &v); let d = c.next(); let e = c.next(); format!("{a:?} {b} {d:?} {e:?}") }
fn ti(v: &[i32], g: &Cell<u64>) -> Result<(impl Iterator<Item = i32> + use<>, i32), String> { if v.is_empty() { return Err("empty".into()); } n(g, 1); let w = v.to_vec(); let l = v.len() as i32; Ok((w.into_iter().map(|x| x + 1), l)) }
pub fn c_10() -> String { let g = Cell::new(0); let mut o = vec![]; for v in [&[1, 2][..], &[], &[7]] { match ti(v, &g) { Ok((i, l)) => { n(&g, 2); o.push(format!("{l}:{:?}", i.collect::<Vec<_>>())) } Err(e) => o.push(e) } } format!("{o:?} {}", g.get()) }
fn tq(v: &[i32], g: &Cell<u64>) -> Result<i32, String> { let (i, l) = ti(v, g)?; let mut s = l; for x in i { if x > 5 { return Err(format!("big{x}")); } s += n(g, x); } Ok(s) }
pub fn c_11() -> String { let g = Cell::new(0); format!("{:?} {:?} {:?} {}", tq(&[1, 2], &g), tq(&[], &g), tq(&[1, 9, 2], &g), g.get()) }
fn oi(v: Option<&[i32]>, g: &Cell<u64>) -> impl Iterator<Item = i32> { let k = n(g, 5); v.into_iter().flatten().map(move |x| x + k) }
pub fn c_12() -> String { let g = Cell::new(0); format!("{:?} {:?} {}", oi(Some(&[1, 2]), &g).collect::<Vec<_>>(), oi(None, &g).count(), g.get()) }
pub fn c_13() -> String { let g = Cell::new(0); let v = [3, 1, 2]; let (a, r) = match v.first() { Some(3) => (Some(&v[0]), v[1..].iter()), _ => (None, v.iter()) }; n(&g, 1); let mut o = vec![]; for x in a.into_iter().chain(r) { o.push(n(&g, *x)); } format!("{o:?} {}", g.get()) }
enum E { P(Box<dyn Fn(i32) -> i32>), Q(i32) }
pub fn c_14() -> String { let k = 3; let v = vec![E::P(Box::new(move |x| x + k)), E::Q(4), E::P(Box::new(|x| x * x))]; v.iter().map(|e| match e { E::P(f) => f(5), E::Q(x) => *x }.to_string()).collect::<Vec<_>>().join(",") }
struct H<'a> { f: &'a dyn Fn(i32) -> i32, k: i32 }
impl H<'_> { fn go(&self, x: i32) -> i32 { let a = (self.f)(x); if a > 10 { return a; } (self.f)(a + self.k) } }
pub fn c_15() -> String { let g = Cell::new(0); let f = |x: i32| n(&g, x * 2); let h = H { f: &f, k: 1 }; let i = H { f: &|x| x - 1, k: 5 }; format!("{} {} {} {}", h.go(2), h.go(9), i.go(3), g.get()) }
fn dd(x: &dyn std::fmt::Display, y: &dyn std::fmt::Debug) -> String { format!("{x:>4}|{y:?}|{x}") }
pub fn c_16() -> String { format!("{} {}", dd(&5, &"a"), dd(&"b", &vec![1])) }
pub fn c_17() -> String { let v: Vec<Box<dyn T>> = vec![Box::new(A(1)), Box::new(b())]; let i = v.iter().position(|x| x.a() == 6); let mut w = v; let l = w.pop().map(|x| x.a()); format!("{i:?} {l:?} {}", w.len()) }

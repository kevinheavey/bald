use std::cell::*; use std::collections::*; use std::rc::Rc; use std::sync::{*, atomic::*};
fn n(a: &Cell<u32>, k: u32) -> u32 { a.set(a.get().wrapping_mul(31).wrapping_add(k)); k }
#[derive(Default)] struct W { h: Vec<Box<dyn Send>>, k: u32 }
pub fn c_3() -> String { let g = &Cell::new(0); let mut w = W::default(); w.h.push(Box::new(5u8)); w.h.push(Box::new("x".to_string())); let l = w.h.len(); w.h.pop(); format!("{l} {} {}", w.h.len(), w.k) }
type RI<'a> = Result<std::vec::IntoIter<u32>, String>;
fn ri<'a>(g: &'a Cell<u32>, k: u32) -> RI<'a> { n(g, k); if k > 3 { Err(format!("e{k}")) } else { Ok((0..k).collect::<Vec<_>>().into_iter()) } }
pub fn c_4() -> String { let g = &Cell::new(0); let mut o = vec![]; for k in [2, 5, 3] { match ri(g, k) { Ok(i) => o.extend(i.map(|x| n(g, x))), Err(e) => o.push(e.len() as u32) } } format!("{o:?} {}", g.get()) }
fn q<'a>(g: &'a Cell<u32>, k: u32) -> Result<u32, String> { let mut i = ri(g, k)?; let a = i.next().ok_or("none")?; n(g, 50); let s: u32 = i.map(|x| n(g, x)).sum(); Ok(a * 100 + s) }
pub fn c_5() -> String { let g = &Cell::new(0); format!("{:?} {:?} {:?} {}", q(g, 0), q(g, 3), q(g, 9), g.get()) }
fn im<'a>(g: &'a Cell<u32>, v: &'a [u32], k: u32) -> Result<impl Iterator<Item = u32> + 'a, String> { n(g, k); if v.is_empty() { return Err("empty".into()); } let h = v[0]; Ok(v.iter().map(move |x| n(g, *x) + h).filter(move |x| *x != k)) }
fn im2<'a>(g: &'a Cell<u32>, v: &'a [u32]) -> Result<Vec<u32>, String> { let mut o = vec![]; for x in im(g, v, 3)? { if x > 9 { break; } o.push(x); n(g, 60); } Ok(o) }
pub fn c_6() -> String { let g = &Cell::new(0); format!("{:?} {:?} {:?} {}", im2(g, &[1, 2, 3]), im2(g, &[]), im2(g, &[4, 9, 1]), g.get()) }
pub fn c_7() -> String { let g = &Cell::new(0); let v = [1, 2]; let i = im(g, &v, 0).map(|i| i.map(|x| x * 2)); n(g, 70); let r = i.map(|i| i.collect::<Vec<_>>()); format!("{r:?} {}", g.get()) }
pub fn c_8() -> String { let g = &Cell::new(0); let v = [1, 2]; let i = im(g, &v, 0).unwrap(); n(g, 70); let r: u32 = i.sum(); format!("{r:?} {}", g.get()) }
pub fn c_9() -> String { let g = &Cell::new(0); let v = [1, 2, 7]; let Ok(mut i) = im(g, &v, 0) else { return "e".into() }; let a = i.next(); n(g, 80); let b = i.next(); let c = if a == b { i.count() } else { i.fold(0, |a, x| a + x as usize) }; format!("{a:?} {b:?} {c} {}", g.get()) }
fn rr<'a>(g: &'a Cell<u32>, v: &'a [u32]) -> impl Iterator<Item = Result<u32, String>> + 'a { v.iter().map(|&x| { n(g, x); if x == 4 { Err("four".to_string()) } else { Ok(x + 1) } }) }
pub fn c_10() -> String { let g = &Cell::new(0); let a: Result<Vec<u32>, String> = rr(g, &[1, 4, 2]).collect(); let b: Result<u32, String> = rr(g, &[1, 2]).sum(); let c = rr(g, &[4, 1]).flatten().count(); format!("{a:?} {b:?} {c} {}", g.get()) }
pub fn c_11() -> String { let g = &Cell::new(0); let a = rr(g, &[1, 4, 2]).map(|r| r.map(|x| x * 2)).filter_map(Result::ok).collect::<Vec<_>>(); let mut i = rr(g, &[4, 5]); let e = i.next().unwrap().unwrap_err(); let f = i.next(); format!("{a:?} {e} {f:?} {:?} {}", i.next(), g.get()) }
fn tf<'a>(g: &'a Cell<u32>, v: &[u32]) -> Result<u32, String> { let mut t = 0; for r in rr(g, v).skip(1) { let r = r?; if r == 3 { continue; } t += r; } Ok(t) }
pub fn c_12() -> String { let g = &Cell::new(0); format!("{:?} {:?} {}", tf(g, &[4, 2, 6]), tf(g, &[1, 5, 4, 5]), g.get()) }
pub fn c_13() -> String { let g = &Cell::new(0); let r = rr(g, &[1, 2, 4, 5]).try_fold(0, |a, x| { n(g, 77); x.map(|x| a + x) }); let s = rr(g, &[3]).try_for_each(|x| { x?; Ok::<(), String>(()) }); let p = rr(g, &[1, 4]).position(|x| x.is_err()); format!("{r:?} {s:?} {p:?} {}", g.get()) }
fn oi<'a>(g: &'a Cell<u32>, k: u32) -> Option<impl Iterator<Item = u32> + 'a> { (n(g, k) > 1).then(|| (0..k).map(|x| n(g, x + 1))) }
pub fn c_14() -> String { let g = &Cell::new(0); let a = oi(g, 1).is_none(); let b = oi(g, 3).into_iter().flatten().take(2).collect::<Vec<_>>(); let c = oi(g, 2).map_or(0, |i| i.max().unwrap()); format!("{a} {b:?} {c} {}", g.get()) }
struct K { o: OnceCell<String>, n: Cell<u32> }
impl K { fn v(&self) -> &str { self.o.get_or_init(|| { self.n.set(self.n.get() + 1); format!("v{}", self.n.get()) }) } fn t(&mut self) -> Option<String> { self.o.take() } }
pub fn c_16() -> String { let g = &Cell::new(0); let mut k = K { o: OnceCell::new(), n: Cell::new(4) }; let a = k.v().to_string(); let b = k.v().len(); let c = k.t(); let d = k.o.get().is_none(); let e = k.v().to_string(); format!("{a} {b} {c:?} {d} {e} {}", k.n.get()) }
pub fn c_17() -> String { let g = &Cell::new(0); let l = LazyLock::new(|| { n(g, 9); 4u32 }); n(g, 1); let a = *l + 1; n(g, 2); format!("{a} {} {}", *l, g.get()) }
pub fn c_18() -> String { let g = &Cell::new(0); let k = K { o: OnceCell::new(), n: Cell::new(0) }; let c = k.o.set("q".into()); let d = k.o.set("r".into()); format!("{c:?} {d:?} {} {}", k.v(), k.n.get()) }
fn mz<'a>(g: &'a Cell<u32>, m: &Mutex<Option<Vec<u32>>>, k: u32) -> Option<u32> { let mut l = m.lock().unwrap(); let v = l.as_mut()?; v.push(n(g, k)); if k == 2 { return v.first().copied(); } let t = l.take()?; Some(t.len() as u32) }
pub fn c_19() -> String { let g = &Cell::new(0); let m = Mutex::new(Some(vec![7])); let r = (mz(g, &m, 2), mz(g, &m, 3), mz(g, &m, 2)); format!("{r:?} {:?} {}", m.into_inner().unwrap(), g.get()) }
pub fn c_20() -> String { let g = &Cell::new(0); let r = Rc::new(RefCell::new(vec![1])); let s = r.clone(); s.borrow_mut().push(2); let t = r.borrow().iter().map(|x| x + s.borrow().len() as i32).collect::<Vec<_>>(); format!("{t:?} {}", Rc::strong_count(&r)) }
pub fn c_41() -> String { let g = &Cell::new(0); let a = [im2(g, &[1]).is_ok(), im(g, &[], 1).is_err(), im(g, &[], 2).is_ok(), im(g, &[], 3).is_ok_and(|mut i| i.next().is_some())]; format!("{a:?} {}", g.get()) }
fn ie<'a>(g: &'a Cell<u32>, v: &'a [u32], k: usize) -> Result<impl Iterator<Item = u32> + 'a, u32> { if k > 1 { return Err(v[k]); } Ok(v.iter().map(move |x| n(g, *x))) }
pub fn c_42() -> String { let g = &Cell::new(0); let r = ie(g, &[1], 5).is_ok(); format!("{r} {}", g.get()) }
pub fn c_43() -> String { let g = &Cell::new(0); let Ok(i) = ie(g, &[1], 5) else { return "e".into() }; format!("{} {}", i.count(), g.get()) }
pub fn c_44() -> String { let g = &Cell::new(0); let mut t = 0; for x in ie(g, &[1, 2, 3], 2).into_iter().flatten() { t += x; } if let Err(_) = ie(g, &[1, 2, 3], 2) { t += 5; } format!("{t} {}", g.get()) }
pub fn c_45() -> String { let g = &Cell::new(0); let mut t = 0; for x in im(g, &[], 2).into_iter().flatten() { t += x; } match im(g, &[], 3) { Ok(_) => t = 1, _ => t = 2 } if let Err(_) = im(g, &[], 2) { t += 5; } format!("{t} {}", g.get()) }

use std::cell::{Cell, RefCell};
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};
type Log = Cell<u64>;
struct D<'a> { log: &'a Log, id: u64 }
impl Drop for D<'_> { fn drop(&mut self) { note(self.log, self.id); } }
fn note(l: &Log, x: u64) { l.set(l.get() * 10 + x); }
fn log() -> Log { Cell::new(0) }
fn read(l: &Log) -> String { l.get().to_string() }
fn d(l: &Log, id: u64) -> D<'_> { D { log: l, id } }
fn eat(x: D) -> u64 { x.id }
fn pass<'a>(x: D<'a>) -> D<'a> { x }
struct Two<'a> { a: D<'a>, b: D<'a> }
fn fail(l: &Log, x: u64) -> Option<u64> { note(l, x); (x > 5).then_some(x) }
pub fn c_scope() -> String { let l = log(); { let _a = d(&l, 1); let _b = d(&l, 2); note(&l, 3); } read(&l) }
pub fn c_shadow() -> String { let l = log(); { let a = d(&l, 1); let a = d(&l, a.id + 1); note(&l, 9); let _ = &a; } read(&l) }
pub fn c_wild() -> String { let l = log(); { let _ = d(&l, 1); let _x = d(&l, 2); note(&l, 3); } read(&l) }
pub fn c_stmt() -> String { let l = log(); { d(&l, 1); note(&l, 2); d(&l, 3).id; note(&l, 4); } read(&l) }
pub fn c_assign() -> String { let l = log(); { let mut a = d(&l, 1); note(&l, 5); a = d(&l, 2); note(&l, 6); a.id = 3; } read(&l) }
pub fn c_move_call() -> String { let l = log(); { let a = d(&l, 1); let b = d(&l, 2); eat(a); note(&l, 5); let _ = &b; } read(&l) }
pub fn c_move_some() -> String { let l = log(); for k in 0..2 { let a = d(&l, 1); let _b = d(&l, 2); if k == 1 { eat(a); note(&l, 5); } else { note(&l, 6); } note(&l, 7); } read(&l) }
pub fn c_move_match() -> String { let l = log(); for k in 0..3 { let a = d(&l, 1); match k { 0 => { eat(a); } 1 => note(&l, 4), _ => drop(a) } note(&l, 7); } read(&l) }
pub fn c_return_early() -> String { fn f(l: &Log, k: u64) -> u64 { let a = d(l, 1); if k == 0 { return a.id; } let _b = d(l, 2); if k == 1 { return eat(a); } 0 } let l = log(); for k in 0..3 { f(&l, k); note(&l, 9); } read(&l) }
pub fn c_question() -> String { fn f(l: &Log, k: u64) -> Option<u64> { let _a = d(l, 1); let x = fail(l, k)?; let _b = d(l, 2); let y = fail(l, k - 3)?; Some(x + y) } let l = log(); for k in [4, 7, 9] { f(&l, k); note(&l, 0); } read(&l) }
pub fn c_break() -> String { let l = log(); for k in 0..3 { let _a = d(&l, k + 1); if k == 1 { continue; } let _b = d(&l, k + 5); if k == 2 { break; } note(&l, 9); } read(&l) }
pub fn c_break_value() -> String { let l = log(); let r = loop { let a = d(&l, 1); let b = d(&l, 2); note(&l, 3); break if a.id == 1 { b } else { a }; }; note(&l, 4); drop(r); read(&l) }
pub fn c_vec() -> String { let l = log(); { let v = vec![d(&l, 1), d(&l, 2), d(&l, 3)]; note(&l, v.len() as u64 + 4); } read(&l) }
pub fn c_vec_pop() -> String { let l = log(); { let mut v = vec![d(&l, 1), d(&l, 2), d(&l, 3)]; v.pop(); note(&l, 5); let x = v.remove(0); note(&l, 6); let _ = &x; } read(&l) }
pub fn c_vec_truncate() -> String { let l = log(); { let mut v = vec![d(&l, 1), d(&l, 2), d(&l, 3)]; v.truncate(1); note(&l, 5); v.clear(); note(&l, 6); } read(&l) }
pub fn c_vec_iter() -> String { let l = log(); { for x in vec![d(&l, 1), d(&l, 2), d(&l, 3)] { note(&l, 5); if x.id == 2 { break; } } note(&l, 6); } read(&l) }
pub fn c_vec_set() -> String { let l = log(); { let mut v = vec![d(&l, 1), d(&l, 2)]; v[0] = d(&l, 4); note(&l, 5); } read(&l) }
pub fn c_struct_fields() -> String { let l = log(); { let t = Two { b: d(&l, 2), a: d(&l, 1) }; note(&l, 5); let _ = &t; } read(&l) }
pub fn c_struct_part() -> String { let l = log(); { let t = Two { a: d(&l, 1), b: d(&l, 2) }; let b = t.b; note(&l, 5); let _c = d(&l, 3); let _ = &b; } read(&l) }
pub fn c_destructure() -> String { let l = log(); { let Two { a, b } = Two { a: d(&l, 1), b: d(&l, 2) }; note(&l, 5); let _ = (&a, &b); } read(&l) }
pub fn c_destructure_rest() -> String { let l = log(); { let Two { a, .. } = Two { a: d(&l, 1), b: d(&l, 2) }; note(&l, 5); let _ = &a; } read(&l) }
pub fn c_destructure_wild() -> String { let l = log(); { let t = Two { a: d(&l, 1), b: d(&l, 2) }; let Two { a: _, b } = t; note(&l, 5); let _ = &b; } read(&l) }
pub fn c_tuple() -> String { let l = log(); { let (a, _) = (d(&l, 1), d(&l, 2)); note(&l, 5); let _ = &a; } read(&l) }
pub fn c_option_take() -> String { let l = log(); { let mut o = Some(d(&l, 1)); let x = o.take(); note(&l, 5); o = Some(d(&l, 2)); drop(x); note(&l, 6); let _ = &o; } read(&l) }
pub fn c_option_replace() -> String { let l = log(); { let mut o = Some(d(&l, 1)); o.replace(d(&l, 2)); note(&l, 5); o = None; note(&l, 6); let _ = &o; } read(&l) }
pub fn c_mem_replace() -> String { let l = log(); { let mut a = d(&l, 1); let b = std::mem::replace(&mut a, d(&l, 2)); note(&l, 5); let _ = (&a, &b); } read(&l) }
pub fn c_if_let() -> String { let l = log(); { if let Some(x) = Some(d(&l, 1)) { note(&l, x.id + 4); } note(&l, 6); } read(&l) }
pub fn c_if_let_else() -> String { let l = log(); { if let Some(_x) = Some(d(&l, 1)).filter(|_| false) { note(&l, 5); } else { note(&l, 6); } note(&l, 7); } read(&l) }
pub fn c_match_temp() -> String { let l = log(); { match d(&l, 1).id { 1 => note(&l, 5), _ => note(&l, 6) } note(&l, 7); } read(&l) }
pub fn c_if_temp() -> String { let l = log(); { if d(&l, 1).id == 1 { note(&l, 5) } note(&l, 7); } read(&l) }
pub fn c_arg_temp() -> String { let l = log(); { note(&l, d(&l, 1).id + d(&l, 2).id); note(&l, 7); } read(&l) }
pub fn c_let_ref() -> String { let l = log(); { let a = &d(&l, 1); note(&l, 5); let b = d(&l, 2).id; note(&l, a.id + b); } read(&l) }
pub fn c_block_tail() -> String { let l = log(); { let x = { let a = d(&l, 1); let _b = d(&l, 2); a.id + 4 }; note(&l, x); } read(&l) }
pub fn c_block_move() -> String { let l = log(); { let x = { let a = d(&l, 1); let _b = d(&l, 2); a }; note(&l, 5); let _ = &x; } read(&l) }
pub fn c_params() -> String { fn f(l: &Log, _a: D, _: D, _c: D) { let _x = d(l, 4); note(l, 5); } let l = log(); f(&l, d(&l, 1), d(&l, 2), d(&l, 3)); read(&l) }
pub fn c_pass() -> String { let l = log(); { let a = pass(pass(d(&l, 1))); let _b = pass(d(&l, 2)); note(&l, 5); let _ = &a; } read(&l) }
pub fn c_arg_question() -> String { fn g(_a: D, x: u64, _b: D) -> u64 { x } fn f(l: &Log, k: u64) -> Option<u64> { Some(g(d(l, 1), fail(l, k)?, d(l, 2))) } let l = log(); f(&l, 4); note(&l, 0); f(&l, 7); read(&l) }
pub fn c_struct_question() -> String { fn f(l: &Log, k: u64) -> Option<Two<'_>> { Some(Two { b: d(l, 1), a: { fail(l, k)?; d(l, 2) } }) } let l = log(); f(&l, 4); note(&l, 0); f(&l, 7); read(&l) }
pub fn c_vec_question() -> String { fn f(l: &Log) -> Option<()> { let mut v = vec![]; for k in [7, 8, 4, 9] { v.push(d(l, k)); fail(l, k)?; } None } let l = log(); f(&l); read(&l) }
pub fn c_late_init() -> String { let l = log(); { let a; let _b = d(&l, 2); a = d(&l, 1); note(&l, a.id + 4); } read(&l) }
pub fn c_maybe_init() -> String { let l = log(); for k in 0..2 { let a; if k == 1 { a = d(&l, 1); note(&l, a.id + 4); } let _b = d(&l, 2); note(&l, 6); } read(&l) }
pub fn c_boxed() -> String { let l = log(); { let b = Box::new(d(&l, 1)); let x = *b; note(&l, 5); let _ = &x; } read(&l) }
pub fn c_arc() -> String { let l = log(); { let a = Arc::new(d(&l, 1)); let b = a.clone(); drop(a); note(&l, 5); drop(b); note(&l, 6); } read(&l) }
pub fn c_closure() -> String { let l = log(); { let a = d(&l, 1); let f = move |x: u64| a.id + x; note(&l, f(4)); let _b = d(&l, 2); note(&l, f(5)); } read(&l) }
pub fn c_cell_take() -> String { fn f(c: &RefCell<Vec<u64>>, k: u64) -> Option<u64> { let mut v = c.take(); v.push(k); if k == 2 { return None; } let r = (v.len() < 3).then_some(k)?; c.replace(v); Some(r) } let c = RefCell::new(vec![1]); let a = (f(&c, 5), f(&c, 6), f(&c, 2), f(&c, 7)); format!("{a:?} {:?}", c.into_inner()) }
pub fn c_cell_swap() -> String { let a = Cell::new(1); let b = Cell::new(2); a.swap(&b); let o = a.replace(a.get() + b.get()); b.set(a.take() + b.get()); format!("{o} {} {}", a.get(), b.get()) }
pub fn c_cell_order() -> String { let a = Cell::new(1); let f = |x: i32| { a.set(a.get() * 2 + x); a.get() }; let r = a.get() * 100 + f(1) * 10 + a.get() + f(0); format!("{r} {}", a.get()) }
pub fn c_cell_args() -> String { fn g(a: i32, b: i32, c: i32) -> i32 { a * 100 + b * 10 + c } fn s(c: &Cell<i32>) -> i32 { c.set(c.get() + 1); c.get() } let c = Cell::new(1); let r = g(c.get(), s(&c), c.get()); let q = [c.get(), s(&c), c.get()]; let t = c.get() - s(&c) * c.get(); format!("{r} {q:?} {t}") }
pub fn c_cell_index() -> String { fn s(c: &Cell<usize>) -> usize { c.set(c.get() + 1); c.get() } let c = Cell::new(0); let mut v = [1, 2, 3, 4, 5]; v[s(&c)] = c.get(); v[c.get()] += s(&c); v[c.get()] = s(&c); v[s(&c)] += c.get() * 10; format!("{v:?} {}", c.get()) }
pub fn c_cell_format() -> String { fn s(c: &Cell<usize>) -> usize { c.set(c.get() + 1); c.get() } let c = Cell::new(0); format!("{1} {0} {2}", s(&c), s(&c), c.get()) }
pub fn c_cell_opt() -> String { fn s(c: &Cell<i32>) -> i32 { c.set(c.get() * 2 + 1); c.get() } let c = Cell::new(1); let r = Some(s(&c)).unwrap_or(s(&c)); let q = Some(c.get()).map_or(s(&c), |x| x); let p = s(&c).max(s(&c) - 100); format!("{r} {q} {p} {}", c.get()) }
pub fn c_cell_let() -> String { fn s(c: &Cell<i32>) -> i32 { c.set(c.get() + 1); c.get() } let c = Cell::new(1); let a = c.get(); let mut n = 5; n += s(&c) + a; n -= { c.set(9); c.get() } - a; let z = (a, c.get(), s(&c), c.get()); format!("{n} {z:?}") }
pub fn c_cell_struct_base() -> String { #[derive(Debug, Clone, Copy)] struct Q { a: i32, b: i32, c: i32 } fn s(c: &Cell<i32>) -> i32 { c.set(c.get() + 1); c.get() } fn q(c: &Cell<i32>) -> Q { let a = s(c); Q { a, b: a, c: a } } let c = Cell::new(0); let r = Q { b: s(&c), ..q(&c) }; format!("{r:?}") }
pub fn c_atomic_order() -> String { let a = AtomicU64::new(1); fn s(a: &AtomicU64) -> u64 { a.fetch_add(1, Ordering::Relaxed) } let r = s(&a) * 100 + a.load(Ordering::Relaxed) * 10 + s(&a); let mut v = [0u64; 6]; v[s(&a) as usize] = a.load(Ordering::Relaxed); format!("{r} {v:?} {1} {0}", s(&a), s(&a)) }
pub fn c_refcell_borrow() -> String { let c = RefCell::new(vec![1, 2]); let n = c.borrow().len(); c.borrow_mut().push(n); let m = c.borrow()[c.borrow().len() - 1]; c.borrow_mut()[0] = m + 5; format!("{:?}", c.borrow()) }
pub fn c_refcell_replace() -> String { let c = RefCell::new(3); let o = c.replace(*c.borrow() + 1); let p = c.replace_with(|x| *x * 2); format!("{o} {p} {:?}", c.into_inner()) }

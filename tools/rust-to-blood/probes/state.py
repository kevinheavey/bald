# State in cells, locks, maps, queues and options, with early exits.
import random, sys
seed = int(sys.argv[1])
r = random.Random(seed * 32452843)
HEAD = '''use std::{cell::{Cell, RefCell}, collections::{BTreeMap, BTreeSet, BinaryHeap, HashMap, VecDeque}, sync::{Mutex, RwLock, atomic::{AtomicU32, Ordering}}, rc::Rc, cmp::Reverse};
struct S { m: BTreeMap<i32, Vec<i32>>, g: HashMap<i32, Vec<i32>>, h: HashMap<i32, String>, q: VecDeque<i32>, p: BinaryHeap<Reverse<(i32, i32)>>, o: Option<Vec<i32>>, r: RefCell<Vec<i32>>, l: (i32, Vec<i32>), w: BTreeSet<i32>, c: Cell<i32>, a: AtomicU32, k: Cell<i32>, n: [Option<i32>; 3], log: Vec<i32> }
#[derive(Default, Debug)] struct N { v: i32, next: Option<Box<N>> }
fn chk(x: i32) -> Option<i32> { if x % 4 == 0 { None } else { Some(x) } }
fn res(x: i32) -> Result<i32, String> { if x % 5 == 0 { Err(format!("e{x}")) } else { Ok(x) } }
fn up(v: &mut Vec<i32>, x: i32) -> usize { v.push(x); v.len() }
fn opt(v: Option<&mut Vec<i32>>, x: i32) -> i32 { match v { Some(v) => { v.push(x); v.len() as i32 } None => -x } }
fn row(v: &mut [i32], x: i32) -> i32 { let mut s = 0; for y in v.iter_mut() { *y ^= x; s ^= *y; } s }
impl S {
  fn see(&self) -> String { let mut h: Vec<_> = self.h.iter().collect(); h.sort(); let mut g: Vec<_> = self.g.iter().collect(); g.sort(); let mut q = vec![]; let mut e = self.q.clone(); while let Some(x) = e.pop_front() { q.push(x); } let mut p: Vec<(i32, i32)> = vec![]; let mut e = self.p.clone(); while let Some(x) = e.pop() { p.push(x.0); } format!("{:?} {h:?} {g:?} {:?} {p:?} {:?} {:?} {} {:?} {:?} {} {} {} {:?} {:?}", self.m, q, self.o, 0, self.r.borrow().iter().fold(0, |a: i32, x| a.wrapping_mul(7).wrapping_add(*x)), self.l, self.w, self.c.get(), self.a.load(Ordering::Relaxed), self.k.get(), self.n, self.log) }
  fn t(&self, x: i32) -> i32 { self.c.set(self.c.get().wrapping_mul(3).wrapping_add(x) % 1009); x }
}
'''
c = r.choice
def e(d=1):
    if d == 0: return c(['a', 'a', 'x', '3', '6', 's.c.get()', 's.q.len() as i32', '(a & 3)'])
    y = lambda: e(d - 1)
    return c([y, y, lambda: f's.t({y()})', lambda: f'({y()} ^ {y()})', lambda: f's.m.get(&{y()}).map_or(-1, |v| v.len() as i32)', lambda: f's.r.borrow().iter().sum::<i32>()', lambda: 's.l.0', lambda: f's.q.len() as i32 ^ ({y()})', lambda: f's.n[({y()} & 1) as usize].unwrap_or({y()})', lambda: f's.k.replace({y()})', lambda: f's.c.replace({y()})', lambda: f's.a.fetch_add({y()} as u32 & 7, Ordering::Relaxed) as i32', lambda: f's.h.get(&{y()}).map_or(2, |t| t.len() as i32)', lambda: f's.p.peek().map_or(0, |x| x.0.0)', lambda: 's.o.as_deref().map_or(-2, |v| v.len() as i32)'])()
def f(d=1):
    y = lambda: e(d)
    return c([y, y, y, lambda: f's.q.pop_front().unwrap_or({y()})', lambda: f's.p.pop().map_or({y()}, |x| x.0.1)', lambda: f's.m.remove(&{y()}).map_or(1, |v| v.len() as i32)', lambda: f's.r.borrow_mut().pop().unwrap_or(4)', lambda: f's.o.take().map_or(5, |v| v.len() as i32)', lambda: f's.n[1].take().unwrap_or(9)', lambda: f'std::mem::replace(&mut s.log, vec![{y()}]).len() as i32', lambda: f'{{ let g = &mut s.l; g.0 += 1; g.0 }}', lambda: f's.m.pop_first().map_or(0, |(k, _)| k)', lambda: f's.w.pop_last().unwrap_or(7)', lambda: f's.h.remove(&{y()}).map_or(0, |t| t.len() as i32)', lambda: f'std::mem::take(&mut s.q).len() as i32'])()
def b(): return c([lambda: f'{f()} & 1 == 0', lambda: f'chk({f()}).is_some()', lambda: f'{e()} > 3', lambda: f's.w.insert({f()})', lambda: f's.m.contains_key(&{e()})', lambda: 's.q.is_empty()', lambda: f's.h.contains_key(&{e()})', lambda: f's.w.contains(&{e()})'])()
def ex(lo): return c(['return Ok(a);', f'return Err("x".into());', f'a = res({e()})?;', f'a ^= chk({e()}).ok_or("n")?;', f's.log.push(res({f()})?);'] + (['break;', 'break;', 'continue;'] if lo else []))
def st(lo=False, d=2):
    k = r.randrange(30)
    if d and k < 3: return f'if {b()} {{ {bl(lo, d)} }} else {{ {bl(lo, d)} }}'
    if d and k < 5: return f'if {b()} {{ {bl(lo, d)} {ex(lo)} }}'
    if d and k == 5: return f'for x in 0..{r.randrange(2,5)} {{ {bl(True, d)} }}'
    if d and k == 6: return f'while let Some(x) = s.q.pop_front() {{ fuel -= 1; if fuel < 0 {{ return Ok(-1); }} {bl(True, d)} }}'
    if d and k == 7: return f'match {f()} & 3 {{ 0 => {{ {bl(lo, d)} }} x if chk(x).is_some() && {b()} => {{ {bl(lo, d)} }} _ => {{ {bl(lo, d)} }} }}'
    return c([lambda: f's.m.entry({f()}).or_default().push({f()});', lambda: f's.g.entry({f()}).or_default().push({f()});', lambda: f's.g.insert({f()}, vec![{f()}]);', lambda: f's.m.entry({f()}).and_modify(|v| v.push(1)).or_insert_with(|| vec![a]);', lambda: f'if let Some(v) = s.g.get_mut(&{e()}) {{ v.push(a); if v.len() > 2 {{ {ex(lo)} }} v.push(8); }}', lambda: f's.h.insert({f()}, format!("{{}}", {f()}));', lambda: f's.h.entry({f()}).or_default().push(\'z\');', lambda: f's.q.push_{c(["back","front"])}({f()});', lambda: f's.p.push(Reverse(({f()}, {f()})));', lambda: f's.o = Some(vec![{f()}, {f()}]);', lambda: f'if let Some(v) = &mut s.o {{ v.push(a); let n = v.len() as i32; if n > 3 {{ {ex(lo)} }} v[0] ^= n; }}', lambda: f's.o.get_or_insert_with(|| vec![a, a]).push({e()});', lambda: f'let Some(mut v) = s.o.take() else {{ {c(["return Ok(3);"] + (["break;","continue;"] if lo else []))} }}; v.push({e()}); if {b()} {{ {ex(lo)} }} s.o = Some(v);', lambda: f's.r.borrow_mut().push({c(["a","x","3"])});', lambda: f'{{ let g = &mut s.l; g.1.push(a); if g.1.len() > 1 {{ {ex(lo).replace("s.l.0", "g.0")} }} g.0 ^= g.1.len() as i32; }}', lambda: f's.w.extend([{e()}, a]);', lambda: f'let v = std::mem::take(&mut s.log); for x in &v {{ if *x == a {{ {c(["break;", "continue;"])} }} s.log.push(*x ^ 1); }}', lambda: f's.n[({f()} & 1) as usize] = {c(["chk(" + f() + ")", "Some(" + f() + ")", "s.n[2]"])};', lambda: f'a ^= {f()};', lambda: f'a = {f()};', lambda: f'a ^= up(s.g.entry({f()}).or_default(), a) as i32;', lambda: f'a ^= opt({c(["Some(&mut s.log)", "None"])}, {c(["a", "3"])});', lambda: f'a ^= row({c(["&mut s.log", "&mut s.l.1"])}, a);', lambda: f's.m.retain(|k, v| {{ v.push(*k); k & 1 == a & 1 }});', lambda: f'for v in {c(["&mut s.log", "s.log.iter_mut().skip(1)", "s.log.iter_mut().rev()"])} {{ *v ^= a; if *v > 3 {{ {c(["break;","continue;","return Ok(9);","a = 1;"])} }} *v += 1; }}', lambda: f'let v = std::mem::take(&mut s.log); s.log.extend(v.into_iter().filter(|x| x & 1 == a & 1));', lambda: f'match s.h.get(&{e()}) {{ Some(t) if t.len() > 1 => s.log.push(t.len() as i32), Some(_) => {{ {ex(lo)} }} None => {{}} }}'])()
def bl(lo, d): return ' '.join(st(lo, d - 1) for _ in range(r.randrange(1, 3)))
def fn(i):
    body = ' '.join(st() for _ in range(r.randrange(3, 8)))
    return f'pub fn c_s{i}() -> String {{ let mut s = S {{ m: BTreeMap::new(), g: HashMap::new(), h: HashMap::new(), q: VecDeque::new(), p: BinaryHeap::new(), o: None, r: RefCell::new(vec![]), l: (0, vec![]), w: BTreeSet::new(), c: Cell::new(0), a: AtomicU32::new(0), k: Cell::new(0), n: [None; 3], log: vec![] }}; s.q = (1..6).collect(); s.log = vec![7, 2, 9]; let mut o = String::new(); for x in 0..6 {{ let r = f{i}(&mut s, x); o += &format!("{{r:?}} {{}}\\n", s.see()); }} o }} fn f{i}(s: &mut S, x: i32) -> Result<i32, String> {{ let mut a = x; let mut fuel = 20; {body} Ok(a) }}'
print(HEAD + '\n'.join(fn(i) for i in range(110)))

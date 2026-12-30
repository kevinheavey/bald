# Iterators in variables and structs that are used a step at a time.
import random, sys
r = random.Random(int(sys.argv[1]) * 2750159)
c = r.choice
i = lambda: r.randint(0, 4)
print('''use std::cell::Cell; use std::collections::{HashSet, BTreeMap};
fn n(g: &Cell<u64>, k: u32) -> u32 { g.set(g.get().wrapping_mul(131).wrapping_add(k as u64)); k }
#[derive(Debug, Clone, PartialEq)] pub struct P { k: u32, v: Vec<u32>, s: String } pub enum L { One(P), Many(Vec<P>), No }
fn p(k: u32) -> P { P { k, v: (0..k % 4).collect(), s: "xy"[..(k % 3) as usize].into() } }
impl L { fn all(&self) -> impl Iterator<Item = &P> + Clone { let (a, b): (Option<&P>, &[P]) = match self { L::One(p) => (Some(p), &[]), L::Many(v) => (None, v), L::No => (None, &[]) }; a.into_iter().chain(b.iter()) } }
pub struct Odd<I> { i: I, seen: u32 } impl<'a, I: Iterator<Item = &'a P>> Iterator for Odd<I> { type Item = &'a P; fn next(&mut self) -> Option<&'a P> { loop { let p = self.i.next()?; self.seen += 1; if p.k % 2 == 1 { return Some(p); } } } }
pub struct Two<I> { a: I, b: I, turn: bool, n: u32 } impl<I: Iterator<Item = u32>> Two<I> { fn step(&mut self) -> Option<u32> { self.turn = !self.turn; self.n += 1; if self.turn { self.a.next() } else { self.b.next().or_else(|| self.a.next()) } } fn rest(mut self) -> u32 { let mut t = self.n; while let Some(x) = self.step() { t = t.wrapping_mul(3).wrapping_add(x); if t > 100000 { break; } } t } }
pub struct Runs<'a, I> { i: I, last: Option<&'a P>, k: usize } impl<'a, I: Iterator<Item = &'a P>> Iterator for Runs<'a, I> { type Item = (u32, usize); fn next(&mut self) -> Option<(u32, usize)> { let first = match self.last.take() { Some(p) => p, None => self.i.next()? }; let mut k = 1; for p in self.i.by_ref() { if p.k / 2 != first.k / 2 { self.last = Some(p); break; } k += 1; } self.k += k; Some((first.k, k)) } }
fn odd<'a>(i: impl Iterator<Item = &'a P>) -> Odd<impl Iterator<Item = &'a P>> { Odd { i, seen: 0 } } fn runs<'a, I: Iterator<Item = &'a P>>(i: I) -> impl Iterator<Item = (u32, usize)> { Runs { i, last: None, k: 0 } }''')
# Items of type `&P`, then of type `u32`.
A = lambda: c(['l.iter().flat_map(L::all)', 'l.iter().flat_map(|l| l.all())', 'l.iter().flat_map(L::all).filter(|p| p.k != 3)', 'q.iter()', 'q.iter().filter(|p| p.k > 1)', 'q.iter().rev()', 'q.iter().chain(l[0].all())', f'l[{r.randint(0, 2)}].all()', f'q.iter().skip({i()})', 'odd(q.iter())', 'odd(l.iter().flat_map(L::all))', 'q.iter().step_by(2)', 'l.iter().flat_map(L::all).skip(1)', 'l.iter().map(|l| l.all()).flatten()', 'q[1..].iter().take(3)', 'q.chunks(2).flatten()'])
B = lambda: c(['q.iter().flat_map(|p| p.v.iter().copied())', 'q.iter().flat_map(|p| 0..p.k)', 'q.iter().flat_map(|p| p.v.iter().map(|x| x + p.k))', 'q.iter().flat_map(|p| p.v.iter().rev().copied())', 'q.iter().flat_map(|p| p.v.first().copied())', 'q.iter().flat_map(|p| [p.k, 7])', 'q.iter().flat_map(|p| p.v.iter().copied().chain([p.k]))', 'q.iter().flat_map(|p| p.v.iter().skip(1).copied())', 'q.iter().map(|p| p.k)', '(1..4).flat_map(|x| 0..x)', '(1..4).flat_map(|x| std::iter::repeat_n(x, 2))', 'q.iter().flat_map(|p| p.s.bytes().map(|b| b as u32))', 'q.iter().flat_map(|p| p.v.iter().enumerate().map(|(i, x)| i as u32 * 3 + x))', 'q.iter().filter(|p| p.k > 0).flat_map(|p| p.v.iter().copied().take(2))', f'q.iter().flat_map(|p| p.v.iter().copied().filter(|x| *x != {i()}))', 'q.iter().map(|p| p.k).peekable()', 'q.iter().flat_map(|p| (0..p.k).step_by(2))', 'q.iter().flat_map(|p| p.v.iter().zip(1..).map(|(a, b)| a * b))', 'm.values().flat_map(|v| v.iter().copied())', 'm.iter().flat_map(|(k, v)| v.iter().map(move |x| x + k))', 'q.iter().map(|p| n(g, p.k))', 'q.iter().flat_map(|p| p.v.iter().map(|x| n(g, *x)))', 'q.iter().flat_map(|p| { n(g, p.k); p.v.iter().copied() })'])
def use(v, ref):
    one = 'p.k' if ref else 'p'; k = i()
    return c([f't = t * 3 + {v}.next().map_or(9, |p| {one});', f't = t * 3 + {v}.next().map_or(9, |p| {one});', f'for p in {v}.by_ref() {{ t = t * 3 + {one}; if {one} == {k} {{ break; }} }}', f'for p in {v}.by_ref().take({k}) {{ t += {one}; }}', f'while let Some(p) = {v}.next() {{ if {one} > {k} {{ continue; }} t += {one} + 1; if t % 5 == 0 {{ break; }} }}', f't += {v}.nth({k}).map_or(5, |p| {one});', f't += {v}.clone().count() as u32;', f'let mut z = {v}.clone(); z.next(); t = t * 3 + z.next().map_or(9, |p| {one}) + {v}.next().map_or(8, |p| {one});', f't += {v}.find(|p| p{".k" if ref else ".clone()"} > {k}).map_or(3, |p| {one});', f't += {v}.any(|p| {one} == {k}) as u32;', f't += {v}.position(|p| {one} == {k}).unwrap_or(6) as u32;', f'if let Some(p) = {v}.next() {{ if {one} == {k} {{ return format!("early{{t}}"); }} t += {one}; }}', f't = t * 3 + {v}.next_back().map_or(9, |p| {one});', f't += {v}.size_hint().0 as u32;', f'let Some(p) = {v}.next() else {{ return format!("end{{t}} {{}}", g.get()) }}; t += {one};'])
def end(v, ref):
    one = 'p.k' if ref else 'p'
    return c([f'for p in {v} {{ t = t * 3 + {one}; }}', f't += {v}.map(|p| {one}).sum::<u32>();', f'let z: Vec<_> = {v}.map(|p| {one}).collect(); t = t * 100 + z.len() as u32 * 10 + z.last().copied().unwrap_or(0);', f't = {v}.fold(t, |t, p| t * 3 + {one});', f't += {v}.last().map_or(4, |p| {one});', f't += {v}.count() as u32;', f'drop({v});', f't += {v}.map(|p| {one}).max().unwrap_or(1);', ''])
for k in range(80):
    o = []
    for v in ('a', 'b')[:r.randint(1, 2)]:
        q = r.random()
        if q < 0.1: o.append(f'let mut {v} = Two {{ a: {(x := B())}, b: {x}, turn: false, n: 0 }}; t += {v}.step().unwrap_or(5); let _ = {v}.step(); t = t * 3 + {v}.rest();')
        elif q < 0.2: o.append(f'let mut {v} = runs({A()}); t += {v}.next().map_or(5, |p| p.0 * 5 + p.1 as u32); t = t * 3 + {v}.map(|p| p.0 + p.1 as u32).sum::<u32>();')
        else:
            ref = r.random() < 0.45
            o.append(f'let mut {v} = {A() if ref else B()}; {" ".join(use(v, ref) for _ in range(r.randint(1, 4)))} {end(v, ref)}')
    lists = '&[L::Many(vec![p(1), p(3)]), L::One(p(2)), L::No, L::Many(vec![p(4), p(5)])], &[p(3), p(0), p(2), p(1), p(5)]', '&[L::No, L::No, L::One(p(7))], &[]', '&[L::Many(vec![]), L::One(p(1)), L::One(p(6))], &[p(2), p(3)]'
    print(f'fn u{k}(g: &Cell<u64>, l: &[L], q: &[P], m: &BTreeMap<u32, Vec<u32>>) -> String {{ let mut t = 1u32; {" ".join(o)} format!("{{t}} {{}}", g.get()) }}')
    print(f'pub fn c_l{k}() -> String {{ let g = &Cell::new(0); let m = &BTreeMap::from([(2, vec![1, 2]), (5, vec![]), (6, vec![4])]); [{", ".join(f"u{k}(g, {x}, m)" for x in lists)}].join(" ") }}')

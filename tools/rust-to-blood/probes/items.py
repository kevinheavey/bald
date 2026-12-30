# Arrays and lists that an iterator takes by value, while their places change.
import random, sys
r = random.Random(int(sys.argv[1]))
A = [
    'w.l.into_iter()',
    'w.h.into_iter().map(|s| s.a)',
    'w.g.into_iter().map(|s| s[1])',
    'w.g[1].into_iter()',
    'w.g[w.k].into_iter()',
    'w.l.into_iter().rev()',
    'w.l.into_iter().skip(1)',
    'w.l.into_iter().chain([5])',
    '[5].into_iter().chain(w.l)',
    'w.l.into_iter().zip(w.h).map(|(a, b)| a + b.a)',
    '(0..3).zip(w.l).map(|(a, b)| a + b)',
    'w.g.into_iter().flatten()',
    'w.l.map(|x| x + 1).into_iter()',
    'l.into_iter()',
    'w.l.iter().copied()',
    'w.l.into_iter().filter(|x| *x > 1)',
    'w.l.into_iter().peekable()',
    'w.l.into_iter().map(|x| x * 2).take(2)',
    'w.l.into_iter().step_by(2)',
    'IntoIterator::into_iter(w.l)',
    'w.l',
    'l',
    'w.g[1]',
    'w.v.clone().into_iter()',
    'std::mem::take(&mut w.v).into_iter()',
    'v.into_iter()',
    'v',
    'w.v.drain(..1).collect::<Vec<_>>()',
]
U = [
    'for x in Z { w.mess(); l[2] = 70; t = t * 3 + x; }',
    'for (i, x) in (Z).into_iter().enumerate() { w.l[2] = 5; l[1] = 9; t = t * 3 + x + i as u32; }',
    'for x in Z { w.l = [x, 2, 3]; l = w.l; t = t * 3 + w.l[0] + w.l[1] + x; if x == 2 { break; } }',
    'let mut z = (Z).into_iter(); w.mess(); l[0] = 80; t = z.next().unwrap() * 5 + z.next().unwrap_or(4);',
    'let z = (Z).into_iter(); w.mess(); l = [7; 3]; t = z.sum();',
    't = (Z).into_iter().map(|x| { w.mess(); l[1] += 9; x }).sum();',
    'let q: Vec<u32> = (Z).into_iter().map(|x| { w.l[2] += x; l[2] += x; x + w.l[2] }).collect(); t = q.len() as u32 + q[q.len() - 1];',
    '(Z).into_iter().for_each(|x| { w.mess(); l[2] = 70; t = t * 3 + x; });',
    'for x in Z { for y in Z { w.l[1] += 1; l[1] += 1; t = t * 3 + x * y; } }',
    't = (Z).into_iter().fold(w.mess(), |t, x| t * 3 + x);',
    'for x in Z { v = vec![x, 4]; v.push(3); w.v = v.clone(); t = t * 3 + x + v.len() as u32; }',
]
print("""use std::collections::*; #[derive(Clone, Copy, Debug, PartialEq)] pub struct S { a: u32, b: u32 } #[derive(Clone, Debug)] pub struct W { l: [u32; 3], h: [S; 3], g: [[u32; 2]; 2], v: Vec<u32>, t: Vec<String>, k: usize } fn w() -> W { W { l: [1, 2, 3], h: [S { a: 4, b: 5 }; 3], g: [[6, 7], [8, 9]], v: vec![1, 2, 3], t: vec!["a".into(), "bc".into()], k: 1 } } impl W { fn mess(&mut self) -> u32 { self.l = [9, 8, 7]; self.h[1].a = 50; self.g[1] = [30, 40]; self.v[1] = 60; 1 } }""")
for k, (a, u) in enumerate(r.sample([(a, u) for a in A for u in U], 250)):
    print(f'pub fn c_{k}() -> String {{ let mut w = w(); let mut l = [1, 2, 3]; let mut v = vec![4, 5, 6]; let mut t = 0u32; {u.replace("Z", a)} format!("{{t}} {{w:?}} {{l:?}}") }}')

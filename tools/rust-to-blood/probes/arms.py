# What a pattern binds by copy, in arms and guards that change the place or the scrutinee's parts.
import random, sys
r = random.Random(int(sys.argv[1]) * 122949823)
print('''#[derive(Clone, Copy, Debug, PartialEq)] pub struct P { x: u32, l: [u32; 2] } #[derive(Clone, Copy, Debug, PartialEq)] pub enum K { A(u32, P), B { p: P, n: u32 }, C } #[derive(Clone, Debug)] pub struct W { p: P, k: K, o: Option<P>, t: (u32, [P; 2]), v: Vec<K>, n: u32, s: Option<String>, q: Vec<(u32, P)>, z: Result<P, u32> }
fn p(x: u32) -> P { P { x, l: [x + 1, x + 2] } } fn w(a: u32) -> W { W { p: p(a), k: if a % 2 == 0 { K::A(3, p(4)) } else { K::B { p: p(5), n: 6 } }, o: (a % 3 > 0).then(|| p(7)), t: (8, [p(9), p(10)]), v: vec![K::C, K::A(11, p(12)), K::B { p: p(13), n: 14 }], n: 15, s: Some("ab".into()), q: vec![(16, p(17)), (18, p(19))], z: if a > 2 { Ok(p(20)) } else { Err(21) } } }
impl W { fn mess(&mut self) -> u32 { self.p.x += 100; self.p.l[0] += 1; self.k = match self.k { K::A(a, p) => K::B { p, n: a + 1 }, K::B { p, n } => K::A(n, P { x: p.x + 1, ..p }), K::C => K::C }; self.o = self.o.map(|p| P { x: p.x * 2, ..p }).or(Some(self.p)); self.t.1.swap(0, 1); self.t.0 += 1; self.v.rotate_left(1); self.n += 7; self.q[0].1.l[1] = self.n; self.q[1].0 += 1; self.z = Ok(self.p); self.n } }
fn of(p: P) -> u32 { p.x * 7 + p.l[0] * 3 + p.l[1] }''')
M = [('w.k', ['K::A(n, p)', 'K::B { p, n }']), ('w.o', ['Some(p)']), ('w.t', ['(n, [p, _])', '(n, [_, p])']), ('w.v[1]', ['K::A(n, p)', 'K::B { n, p }']), ('w.v[w.n as usize % 3]', ['K::A(n, p)', 'K::B { n, p }']), ('w.p', ['p @ P { x: n, .. }', 'P { x: n, l: [_, _] }']), ('(w.n, w.p)', ['(n, p)']), ('w.q[1]', ['(n, p)']), ('w.z', ['Ok(p)']), ('(w.k, w.o)', ['(K::A(n, _), Some(p))', '(K::B { p, .. }, _)']), ('w.v[..]', ['[_, K::A(n, p), ..]', '[.., K::B { n, p }]']), ('*w.v.last().unwrap()', ['K::B { p, n }', 'K::A(n, p)']), ('w.q.first().copied()', ['Some((n, p))']), ('w.s.as_deref().map(|s| (s.len() as u32, w.p))', ['Some((n, p))'])]
G = ['', '', ' if G(1) > 0', ' if n > 3', ' if w.n % 2 == 1', ' if p.x > 5', ' if w.v.len() > 2 && p.l[0] > 1']
D = ['w.mess();', 'w.p.x = 55; w.k = K::C;', 'w.o = None; w.t.1[0].x += 3;', 'w.v[1] = K::C; w.v.push(K::C);', 'w.t = (0, [p; 2]);', 'w.n = 0; w.q.clear();', 'w.q[1] = (n, w.p); w.z = Err(n);', 'if n > 5 { w.mess(); }', 'for i in 0..2 { w.v[i] = K::A(n, p); }', 'w = W { n: n + 1, ..w };', 'let mut p = p; p.x = 9; w.p = p;', 'let mut n = n; n += w.mess(); w.n += n;']
S = ['match {E} {{ {A}{G} => {{ {D} t += of(p) + n; }} _ => t += 1 }}', 'match {E} {{ {A}{G} => {{ {D} t += of(p) + n + w.n; }} {A} => {{ t += n; {D} t += p.l[1]; }} _ => {{ w.mess(); t += 1; }} }}', 'if let {A} = {E} {{ {D} t += of(p) * 2 + n; }}', 'if let {A} = {E} && p.x > 4 {{ {D} t += of(p) + n; }}', 'let {A} = {E} else {{ return format!("{{w:?}}") }}; {D} t += of(p) + n;', 'for _ in 0..3 {{ if let {A} = {E} {{ {D} t += of(p) + n; }} }}',
     't += match {E} {{ {A}{G} => {{ {D} n + p.x }} _ => w.n }} * 3 + w.n;', 'let c = |w: &mut W| -> u32 {{ match {E} {{ {A} => {{ w.mess(); of(p) + n + w.n }} _ => 0 }} }}; t += c(&mut w) * 5 + c(&mut w);', 'while let {A} = {E} {{ {D} t += of(p) + n; if t > 200 {{ break; }} }}']
import re
for k in range(200):
    e, arms = r.choice(M); a = r.choice(arms); s = r.choice(S)
    if ' else ' in s and (e in ('w.p', 'w.t', 'w.q[1]') or e.startswith('(w.n')): s = S[2]
    for b in 'np':
        if not re.search(rf'\b{b}\b(?!:)', a): s = s.replace('n = n;', 'n = n;') if False else s
    miss = ''.join(f'let {b} = {v}; ' for b, v in (('n', '2u32'), ('p', 'p(2)')) if not re.search(rf'\b{b}\b(?!:)', a.replace('p @', 'p @').replace('x: n', 'n')))
    d = r.choice(D)
    if e.startswith('w.v[..]'): d = d if 'w =' not in d else 'w.mess();'
    print(f'pub fn c_{k}() -> String {{ let mut w = w({r.randrange(5)}); let mut t = 0u32; {miss}{s.format(E=e, A=a, G=r.choice(G).replace("G(1)", "w.n"), D=d)} format!("{{t}} {{w:?}}") }}')

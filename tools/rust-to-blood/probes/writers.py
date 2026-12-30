# Structs with `&mut` fields, alone and inside other values: their places in arguments, loops, closures and patterns.
import random, sys
r = random.Random(int(sys.argv[1]) * 7368787)
print('''#[derive(Default, Debug, Clone)] pub struct Log { seen: Vec<u32>, total: u32, top: [u32; 2], last: Option<u32> }
pub struct Wr<'a> { log: &'a mut Log, step: u32 } pub struct Pair<'a> { w: Wr<'a>, ends: &'a mut Vec<u32>, n: u32 } pub enum Fd<'a> { No, One(u32, Wr<'a>), Two { a: [u32; 2], w: Wr<'a> } }
pub struct Way { a: Vec<u32>, b: Log, c: u32 } pub struct Look<'a> { a: &'a [u32], k: &'a mut u32 }
impl Wr<'_> { fn put(&mut self, x: u32) -> u32 { self.log.seen.push(x); self.log.total += x * self.step; self.step += 1; self.log.total } fn maybe(&mut self, x: u32) -> Option<u32> { if x > 5 { return None; } self.put(x); Some(self.step) } fn arr(&self, t: [u32; 2], n: u32) -> u32 { t[0] * 100 + n + self.log.top[0] } fn turn(&mut self) -> u32 { self.log.top[0] += 3; self.log.top.swap(0, 1); self.log.top[0] } fn swap(&mut self, l: [u32; 2]) -> [u32; 2] { std::mem::replace(&mut self.log.top, l) } }
impl Pair<'_> { fn go(&mut self, x: u32) -> u32 { self.n += 1; let k = self.w.put(x); self.ends.push(k); self.n * 1000 + k } fn all(&mut self, xs: &[u32]) -> Option<u32> { for &x in xs { let t = self.w.maybe(x)?; self.ends.push(t); } Some(self.go(1)) } }
impl Fd<'_> { fn hit(&mut self, x: u32) -> u32 { match self { Fd::No => x, Fd::One(k, w) => { *k += x; w.put(*k) } Fd::Two { a, w } => { a[0] += x; w.put(a[0]) + w.step + a[1] } } } }
impl Look<'_> { fn next(&mut self) -> Option<u32> { let (x, rest) = self.a.split_first()?; self.a = rest; *self.k += *x; Some(*x + *self.k) } }
fn l() -> Log { Log { seen: vec![1], total: 2, top: [3, 4], last: Some(5) } } fn three(a: u32, b: u32, c: u32) -> u32 { a * 10000 + b * 100 + c }
fn wput(w: &mut Wr<'_>, x: u32) -> u32 { let t = w.put(x); w.log.last = Some(t); t + w.step } fn pput(p: &mut Pair<'_>, x: u32) -> u32 { wput(&mut p.w, x) + p.go(x) } fn both(w: &mut Wr<'_>, e: &mut Vec<u32>) -> u32 { e.push(w.step); w.put(e.len() as u32) } fn opt(o: Option<&mut Wr<'_>>, k: u32) -> u32 { match o { Some(w) => w.put(k), None => k } } fn list(v: &mut Vec<u32>) -> u32 { v.push(9); v.len() as u32 } fn arrs(a: [u32; 2], b: u32, c: [u32; 2]) -> u32 { a[0] * 100 + b * 10 + c[0] }
fn owns(mut w: Wr<'_>, k: u32) -> u32 { w.step += k; w.put(k); w.step } fn hits(f: &mut Fd<'_>, x: u32) -> u32 { let t = f.hit(x); if let Fd::One(k, w) = f { w.log.total += *k; *k = 0; } t }''')
# Statements for a `Wr` that is written W.
WR = ['t += W.put(K);', 't += three(W.put(K), W.step, W.put(1));', 't += W.maybe(K).unwrap_or(7);', 't += W.arr(W.log.top, W.step);', 't += arrs(W.log.top, W.turn(), W.log.top);',
      'let q = W.log.top; t += W.turn() + q[0];', 'let q = W.swap([K, 8]); t += arrs(q, 1, W.log.top);', 't += wput(&mut W, K);', 't += opt(Some(&mut W), K);', 'W.log.total += W.put(K);', 'W.log.top[1] = W.turn() + W.log.top[0];',
      't = t + W.log.total + W.put(K) + W.log.total;', 'let s = std::mem::take(&mut W.log.seen); t += W.put(K); W.log.seen.extend(s);', 't += list(&mut W.log.seen) + W.log.seen[0];', 'if let Some(x) = W.log.last.take() { t += W.put(x); }',
      'if let Some(x) = &mut W.log.last { *x += K; W.step += *x; }', 'for i in 0..3 { if W.log.total > 60 { break; } W.step += i; t += W.put(i); }', 't += [K, 6, 1].iter().map_while(|&i| W.maybe(i)).sum::<u32>();', 'for x in W.log.top { t += W.put(x); }',
      'for x in W.log.seen.clone() { t += x; W.log.seen.push(x + 1); }', 'for x in &mut W.log.seen { *x += W.step; }', 'for x in W.log.seen.iter_mut().rev().take(2) { *x += W.log.total; W.log.total += 1; }', 'let g = &mut *W.log; g.total += K; g.top[0] = g.total;',
      'let g = &mut W; g.step += K; t += g.put(2);', 'let g = &mut W.log.seen; g.push(K); W.step += 1;', 'W.log.seen.retain(|x| *x != K); t += W.log.seen.len() as u32;', 'let n = W.log.seen.len(); W.log.seen[n - 1] += { W.step += 1; W.step };',
      'let mut f = |x: u32| { W.step += x; W.put(x) }; t += f(K) + f(1);', 't += match W.maybe(K) { Some(x) if x > 2 => W.put(x), Some(x) => x, None => W.step };', '*W.log = Log { total: W.log.total + K, ..l() };', 'let o = std::mem::replace(W.log, l()); W.log.total += o.total + o.seen[0];',
      'W.log.seen.sort_by(|a, b| b.cmp(a)); t += W.log.seen[0];', 'let z = W.log.seen.iter().rev().take(2).sum::<u32>(); W.log.total += z;', 'W.log.last = W.log.last.map(|x| x + W.step); t += W.log.last.unwrap_or(3);', 'let c = W.log.clone(); W.turn(); t += c.top[0] + W.log.top[0] + c.total;']
P = ['t += p.go(K);', 't += three(p.go(K), p.n, p.go(1));', 't += p.all(&[1, K, 2]).unwrap_or(7);', 't += pput(p, K);', 't += both(&mut p.w, p.ends);', 'p.ends.extend(p.w.log.top);', 'p.ends.push(p.w.step); p.w.step += p.ends.len() as u32;',
     'for i in 0..p.ends.len() { p.ends[i] += p.w.put(i as u32); }', 'for e in p.ends.iter_mut() { *e += p.w.put(1); p.n += 1; }', 'let q = &mut p.w; q.step += K; p.ends.push(q.put(1));', 'let Pair { w, ends, n } = p; *n += 1; ends.push(w.put(*n)); t += w.step; let p = 0; t += p;',
     'while let Some(x) = p.ends.pop() { t += p.w.put(x % 7); p.n += 1; if p.n % 4 == 3 { break; } }', 'let e = p.ends.drain(..).collect::<Vec<_>>(); for x in e { t += p.go(x % 5); }', 'std::mem::swap(p.ends, &mut p.w.log.seen);']
F = ['t += f.hit(K);', 't += three(f.hit(K), 1, f.hit(1));', 't += hits(&mut f, K);', 'if let Fd::Two { a, w } = &mut f { let q = *a; a[1] = w.put(q[0]); t += w.arr(q, a[1]); }', 'if let Fd::One(k, w) = &mut f { w.step += *k; *k += w.put(*k); }',
     'match &mut f { Fd::No => t += 1, Fd::One(_, w) => STW Fd::Two { w, .. } => STW }', 'if let Fd::One(k, ref mut w) = f { w.step += k; w.put(k); }', 'if matches!(f, Fd::One(2.., _)) { t += f.hit(1); }', 'for i in 0..3 { t += f.hit(i); if t % 5 == 4 { break; } }',
     'if let Fd::Two { a, w } = &mut f { for x in a.iter_mut() { *x += w.put(*x); } }', 'if let Fd::Two { a, w } = &mut f { for x in *a { a[1] += w.put(x); } }']
L = ['while let Some(x) = k.next() { t += x; }', 't += three(k.next().unwrap_or(1), k.next().unwrap_or(2), *k.k);', 'let q = k.a; t += k.next().unwrap_or(3) + q.len() as u32 + k.a.len() as u32;', 'if let Some(x) = k.next() { *k.k += x; t += k.a.iter().sum::<u32>(); }', 'let o = std::mem::take(&mut k.a); t += o.len() as u32; k.next();', 'k.a = &k.a[1..]; t += k.next().map_or(9, |x| x + *k.k);']
def pick(l, n, w=None):
    out = []
    for _ in range(n):
        s = r.choice(l)
        while 'STW' in s: s = s.replace('STW', '{ ' + r.choice(WR).replace('&mut W;', 'w;').replace('&mut W)', 'w)').replace('&mut W,', 'w,').replace('W', 'w') + ' }', 1)
        if w: s = s.replace('W', w)
        out.append('{ ' + s.replace('K', str(r.randrange(1, 8))) + ' }')
    return ' '.join(out)
n = 0
def show(body, more='g'):
    global n; print(f'pub fn c_{n}() -> String {{ let mut g = l(); let mut e = vec![2, 3]; let mut t = 0u32; {body} format!("{{t}} {{g:?}} {{e:?}}") }}'); n += 1
for i in range(60): show(f'{{ let mut w = Wr {{ log: &mut g, step: 1 }}; {pick(WR, 3, "w")} t += w.step; }}')
for i in range(50): show(f'{{ let mut p = Pair {{ w: Wr {{ log: &mut g, step: 1 }}, ends: &mut e, n: 0 }}; let p = &mut p; {pick(P, 1)} {pick(WR, 1, "p.w")} {pick(P, 1)} t += p.n + p.w.step; }}')
for i in range(50): show(f'{{ let mut f = {r.choice(["Fd::One(2, Wr { log: &mut g, step: 1 })", "Fd::Two { a: [4, 5], w: Wr { log: &mut g, step: 1 } }", "Fd::No"])}; {pick(F, 3)} }}')
for i in range(20): show(f'{{ let v = [1, 2, 3, 4]; let mut k = Look {{ a: &v[{r.randrange(3)}..], k: &mut g.total }}; {pick(L, 2)} }}')
for i in range(30): show(f'{{ fn go(w: &mut Wr<\'_>, e: &mut Vec<u32>) -> u32 {{ let mut t = 0; {pick([s.replace("&mut W;", "w;").replace("&mut W)", "w)").replace("&mut W,", "w,") for s in WR], 2, "w")} e.push(w.step); t }} let mut w = Wr {{ log: &mut g, step: 1 }}; t += go(&mut w, &mut e) * 3 + go(&mut w, &mut e) + w.step; }} t += owns(Wr {{ log: &mut g, step: 2 }}, 3);')

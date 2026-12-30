# Values that are dropped, cells and maps, with early exits.
import random,sys
seed=int(sys.argv[1]); R=random.Random(seed*104729); N=70
print('''use std::{cell::*, collections::*};
pub struct D<'a>(&'a Cell<u64>, i32);
impl Drop for D<'_> { fn drop(&mut self) { n(self.0, self.1); } }
impl D<'_> { fn v(&self) -> i32 { self.1 } }
fn n(a: &Cell<u64>, k: i32) -> i32 { a.set(a.get().wrapping_mul(131).wrapping_add(k as u64)); k }
#[derive(Debug, Clone, Default)] pub struct S { p: Vec<i32>, q: Vec<i32>, m: BTreeMap<i32, i32>, h: HashMap<i32, i32>, o: Option<i32>, k: i32, t: [i32; 3], r: Vec<Vec<i32>> }
fn mk() -> S { S { p: vec![3, 1, 4, 1, 5], q: vec![2, 7], m: BTreeMap::from([(1, 10), (3, 30)]), h: HashMap::from([(1, 5), (2, 6)]), o: Some(8), k: 2, t: [1, 2, 3], r: vec![vec![1, 2], vec![], vec![3]] } }''')
def num(d,v):
    c=[lambda:str(R.randint(0,5))]+[lambda x=x:x for x in v]
    if d>0:
        f=lambda:num(d-1,v)
        c+=[lambda:f'n(g, {f()})',lambda:f'n(g, {f()})',lambda:f'D(g, {f()}).v()',lambda:f'{f()}.max({f()})',lambda:f'(n(g, {f()}) + {f()})',lambda:f'(if {f()} > {f()} {{ {f()} }} else {{ {f()} }})']
    return R.choice(c)()
def idx(v): return f'({num(1,v)} as usize % {R.choice([3,5,6])})'
def pro(v,early=None):
    out=[]; v=list(v)
    for i in range(R.randint(0,3)):
        c=[f'let v{i} = {num(2,v)};',f'n(g, {num(1,v)});',f'D(g, {num(0,v)}).v();',f'if {num(1,v)} > {num(0,v)} {{ n(g, 9); }}']
        if early: c.append(f'if {num(1,v)} > {R.randint(2,4)} {{ {early} }}')
        x=R.choice(c); out.append(x)
        if x.startswith('let'): v.append(f'v{i}')
    return ' '.join(out),v
def fun(i):
    k=R.choice(['iter','iter','mut','mut','opt','opt','res','res','tup','clo','mapmut','slice','rows','own'])
    if k=='iter':
        p,v=pro(['c']); e=lambda:num(1,v+['x'])
        st=''.join(R.choice([f'.map(move |x| {{ let x = *x; {e()} }})' if j==0 else f'.map(move |x| {e()})']) if j==0 else R.choice([f'.map(move |x| {e()})',f'.filter(move |x| {{ let x = *x; {e()} > 1 }})',f'.take({num(1,v)} as usize)',f'.skip({num(1,v)} as usize)',f'.take_while(move |x| {{ let x = *x; {e()} < 5 }})',f'.chain([{num(1,v)}, 3])',f'.rev()',f'.enumerate().map(move |(i, x)| x + i as i32)']) for j in range(R.randint(1,3)))
        src=R.choice(['s.p.iter()','s.p[1..].iter()','s.q.iter()',f's.p[{idx(v)}..].iter()','s.r.iter().flatten()','s.m.values()'])
        return k,f"fn f{i}<'a>(g: &'a Cell<u64>, s: &'a S, c: i32) -> impl Iterator<Item = i32> + 'a {{ {p} {src}{st} }}"
    if k=='mut':
        p,v=pro(['c']); t=R.choice([f'&mut s.p[{idx(v)}]',f'&mut s.k',f'&mut s.t[{idx(v)}]',f'if {num(1,v)} > 2 {{ &mut s.p[0] }} else {{ &mut s.k }}',f's.o.get_or_insert({num(1,v)})',f's.m.entry({num(1,v)}).or_insert({num(1,v)})',f's.h.entry({num(1,v)}).or_default()',f's.p.last_mut().unwrap()',f'{{ s.p.push({num(1,v)}); let l = s.p.len(); &mut s.p[l - 1] }}'])
        return k,f"fn f{i}<'a>(g: &Cell<u64>, s: &'a mut S, c: i32) -> &'a mut i32 {{ {p} {t} }}"
    if k=='opt':
        p,v=pro(['c'],R.choice([None,'return None;'])); t=R.choice([f's.p.get_mut({idx(v)})',f's.p.first_mut()',f's.o.as_mut()',f's.h.get_mut(&{num(1,v)})',f's.m.get_mut(&{num(1,v)})',f'Some(&mut s.p[{idx(v)}])',f's.p.iter_mut().find(|x| **x > {R.randint(0,5)})',f'if {num(1,v)} > 2 {{ Some(&mut s.k) }} else {{ None }}',f's.q.last_mut()'])
        return k,f"fn f{i}<'a>(g: &Cell<u64>, s: &'a mut S, c: i32) -> Option<&'a mut i32> {{ {p} {t} }}"
    if k=='res':
        p,v=pro(['c'],R.choice([None,f'return Err({num(1,["c"])});'])); t=R.choice([f's.p.get_mut({idx(v)}).ok_or({num(1,v)})',f's.p.get_mut({idx(v)}).ok_or_else(|| {num(1,v)})',f'Ok(&mut s.k)',f'Ok(&mut s.p[{idx(v)}])',f'match s.q.first_mut() {{ Some(x) => Ok(x), None => Err({num(1,v)}) }}',f's.h.get_mut(&{num(1,v)}).ok_or(7)'])
        return k,f"fn f{i}<'a>(g: &Cell<u64>, s: &'a mut S, c: i32) -> Result<&'a mut i32, i32> {{ {p} {t} }}"
    if k=='tup':
        p,v=pro(['c']); return k,f"fn f{i}<'a>(g: &Cell<u64>, s: &'a mut S, c: i32) -> (&'a mut Vec<i32>, i32, &'a mut i32) {{ {p} (&mut s.p, {num(1,v)}, &mut s.k) }}"
    if k=='clo':
        p,v=pro(['c']); return k,f"fn f{i}<'a>(g: &'a Cell<u64>, c: i32) -> impl Fn(i32) -> i32 + 'a {{ {p} move |x| {num(2,v+['x'])} }}"
    if k=='mapmut':
        p,v=pro(['c']); return k,f"fn f{i}<'a>(g: &Cell<u64>, s: &'a mut S, c: i32) -> &'a mut Vec<i32> {{ {p} {R.choice(['&mut s.p','&mut s.r[0]',f'&mut s.r[{idx(v)}]',f'if {num(1,v)} > 2 {{ &mut s.p }} else {{ &mut s.q }}'])} }}"
    if k=='slice':
        p,v=pro(['c']); return k,f"fn f{i}<'a>(g: &Cell<u64>, s: &'a mut S, c: i32) -> &'a mut [i32] {{ {p} {R.choice(['&mut s.p[1..]','&mut s.p',f'&mut s.p[{idx(v)}..]','&mut s.t',f's.p.split_at_mut({idx(v)}).1'])} }}"
    if k=='rows':
        p,v=pro(['c']); return k,f"fn f{i}<'a>(g: &'a Cell<u64>, s: &'a mut S, c: i32) -> impl Iterator<Item = &'a mut i32> + 'a {{ {p} {R.choice(['s.p.iter_mut()','s.p.iter_mut().skip(1)',f's.p[{idx(v)}..].iter_mut()','s.t.iter_mut().rev()'])} }}"
    p,v=pro(['c']); return k,f"fn f{i}<'a>(g: &'a Cell<u64>, mut f: impl FnMut(i32) -> i32 + 'a, c: i32) -> impl FnMut(i32) -> i32 + 'a {{ {p} move |x| f(x) + {num(1,v)} }}"
def use(i,k,j):
    c=lambda:num(1,['a']); F=f'f{i}(g, &mut s, {c()})'
    a=f'n(g, 6{j});'
    if k=='iter':
        F=f'f{i}(g, &s, {c()})'
        return R.choice([f'for x in {F} {{ a ^= x; {a} }}',f'let z: Vec<i32> = {F}.collect(); o.push(format!("{{z:?}}"));',f'a ^= {F}.sum::<i32>();',f'a = {F}.next().unwrap_or({c()});',f'let z = {F}; {a} a = z.fold(a, |p, x| p.wrapping_mul(3) ^ x);',f'if {F}.any(|x| x == {R.randint(0,5)}) {{ {a} }}',f'let mut z = {F}; let y = z.next(); {a} let w = z.next(); o.push(format!("{{y:?}} {{w:?}}"));',f'for (x, y) in {F}.zip(f{i}(g, &s, 2)) {{ if x > y {{ break; }} a += y; {a} }}',f'let z = {F}.max(); {a} o.push(format!("{{z:?}}"));',f's.k += {F}.count() as i32;'])
    if k=='mut':
        return R.choice([f'*{F} = {c()};',f'*{F} += {c()};',f'let z = {F}; {a} *z += 1; {a}',f'a = *{F}; {a}',f'let z = std::mem::replace({F}, {c()}); a ^= z;',f'{{ let z = {F}; if *z > {c()} {{ *z = 0; }} *z ^= 5; }} {a}',f'std::mem::swap({F}, &mut a);'])
    if k=='opt':
        return R.choice([f'if let Some(x) = {F} {{ *x += {c()}; {a} }}',f'if let Some(x) = {F} {{ *x += 1; {a} }} else {{ n(g, 8); }}',f'let Some(x) = {F} else {{ n(g, 7); return (a, o) }}; {a} *x = 9;',f'match {F} {{ Some(x) => {{ *x ^= 1; a = *x; }} None => a += 1 }}',f'a = {F}.map_or({c()}, |x| *x);',f'a ^= {F}.is_some() as i32;',f'let z = {F}.copied(); {a} o.push(format!("{{z:?}}"));'])
    if k=='res':
        return R.choice([f'match {F} {{ Ok(x) => *x += {c()}, Err(e) => a = e }} {a}',f'if let Ok(x) = {F} {{ *x += {c()}; {a} }}',f'let r = (|| -> Result<i32, i32> {{ let x = {F}?; {a} *x += 2; Ok(*x) }})(); o.push(format!("{{r:?}}"));',f'let r = (|| -> Result<i32, i32> {{ *{F}? += {c()}; {a} Ok(1) }})(); o.push(format!("{{r:?}}"));'])
    if k=='tup':
        return R.choice([f'let (x, y, z) = {F}; {a} x.push(y); *z += y; {a}',f'{{ let (x, _, z) = {F}; for i in x.iter_mut() {{ *i += *z; }} }}'])
    if k=='clo':
        F=f'f{i}(g, {c()})'
        return R.choice([f'let z = {F}; {a} a = z({c()}) ^ z(2);',f'a = {F}({c()});',f'let z: Vec<i32> = s.p.iter().copied().map({F}).collect(); o.push(format!("{{z:?}}"));'])
    if k=='mapmut':
        return R.choice([f'{F}.push({c()});',f'let z = {F}; {a} z.retain(|x| *x != 1); {a}',f'if {F}.pop() == Some(5) {{ {a} }}',f'{F}.extend([{c()}, 2]);',f'a = {F}.len() as i32;'])
    if k=='slice':
        return R.choice([f'{F}.sort();',f'{F}[0] += {c()};',f'for x in {F}.iter_mut() {{ *x += 1; {a} }}',f'let z = {F}; {a} z[0] = z.len() as i32;',f'{F}.reverse(); {a}'])
    if k=='rows':
        return R.choice([f'for x in {F} {{ *x += {c()}; {a} }}',f'{F}.for_each(|x| *x *= 2);',f'for (i, x) in {F}.enumerate() {{ if i == 2 {{ break; }} *x = i as i32; {a} }}',f'if let Some(x) = {F}.next() {{ *x = 7; }}'])
    return R.choice([f'let mut w = 0; {{ let mut z = f{i}(g, |x| {{ w += x; w }}, {c()}); {a} a = z(1) + z({c()}); }} a ^= w;',f'let mut z = f{i}(g, |x| n(g, x), 3); {a} a = z(z({c()}));'])
for i in range(N):
    k,f=fun(i); print(f)
    us=' '.join(use(i,k,j) for j in range(R.randint(1,3)))
    print(f'fn u{i}(g: &Cell<u64>, mut s: S, mut a: i32) -> (i32, Vec<String>, S) {{ let mut o: Vec<String> = vec![]; {us} (a, o, s) }}'.replace('return (a, o)','return (a, o, S::default())'))
    print(f'pub fn c_l{i}() -> String {{ let g = Cell::new(0); let x = u{i}(&g, mk(), 1); let r = format!("{{}} {{:?}} {{:?}} {{:?}} {{:?}} {{:?}} {{}} {{:?}} {{:?}}", x.0, x.1, x.2.p, x.2.q, x.2.m, x.2.o, x.2.k, x.2.t, x.2.r); let h: Vec<Option<&i32>> = (0..6).map(|i| x.2.h.get(&i)).collect(); let r = format!("{{r}} {{h:?}} {{}}", g.get()); r }}')

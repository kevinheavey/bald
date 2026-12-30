# Integers of all widths, in plain, `const` and generic code, and operands that change what the
# other ones read: in calls, literals, indexes, compound assignments and the ends of ranges.
import random, sys
r = random.Random(int(sys.argv[1]) * 433494437)
c = r.choice
T = ['u8', 'i8', 'u16', 'i16', 'u32', 'i32', 'u64', 'i64', 'usize', 'isize', 'u128', 'i128']
bits = lambda t: 64 if t.endswith('size') else int(t[1:])
def lit(t):
    b = bits(t); lo, hi = (-(1 << b - 1), (1 << b - 1) - 1) if t[0] == 'i' else (0, (1 << b) - 1)
    v = c([0, 1, 2, 3, 5, 7, hi, hi - 1, lo, lo + 1, hi // 2, hi // 3, r.randint(lo, hi), r.randint(0, 100)])
    return f'({v}{t})' if v != lo or t[0] != 'i' else f'{t}::MIN'
def e(t, d, vs):
    if d == 0 or r.random() < 0.15:
        own = [v for v, u in vs if u == t]
        return c(own) if own and r.random() < 0.7 else lit(t)
    a, b = e(t, d - 1, vs), e(t, d - 1, vs)
    u = c(T); n = r.randint(0, bits(t) - 1)
    k = [f'{a}.wrapping_add({b})', f'{a}.wrapping_sub({b})', f'{a}.wrapping_mul({b})', f'({a} & {b})', f'({a} | {b})', f'({a} ^ {b})', f'!{a}', f'({a} >> {n})', f'({a} << {n})', f'{a}.wrapping_shl({c([n, n + 70, 255])})', f'{a}.wrapping_shr({c([n, n + 70])})', f'({e(u, d - 1, vs)} as {t})', f'({e(u, d - 1, vs)} as {t})', f'{a}.min({b})', f'{a}.max({b})', f'({a} / {b}.max(1))', f'({a} % {b}.max(1))', f'{a}.saturating_add({b})', f'{a}.saturating_sub({b})', f'{a}.checked_add({b}).unwrap_or({lit(t)})', f'{a}.checked_mul({b}).unwrap_or({lit(t)})', f'{a}.checked_div({b}).unwrap_or(3)', f'{a}.overflowing_add({b}).0', f'({a}.overflowing_sub({b}).1 as {t})', f'({a} < {b}) as {t}', f'{a}.rotate_left({n})', f'({a}.count_ones() as {t})', f'({a}.leading_zeros() as {t})', f'({a}.trailing_zeros() as {t})', f'{a}.swap_bytes()', f'{t}::from_le_bytes({a}.to_be_bytes())', f'if {a} > {b} {{ {b} }} else {{ {a} }}', f'({a} as {u} as {t})', f'({a} + {b})', f'({a} - {b})', f'({a} * {b})', f'{t}::try_from({e(u, d - 1, vs)}).unwrap_or({lit(t)})', f'{a}.wrapping_pow({r.randint(0, 5)})', f'{a}.abs_diff({b}) as {t}', f'{a}.rem_euclid({b}.max(1))']
    if t[0] == 'i': k += [f'{a}.wrapping_neg()', f'{a}.wrapping_abs()', f'({a}.signum())', f'({a}.unsigned_abs() as {t})', f'-{a}.max({t}::MIN + 1)']
    else: k += [f'{a}.is_power_of_two() as {t}', f'({a} >> 1).next_multiple_of({r.randint(1, 9)})', f'{a}.div_ceil({b}.max(1))']
    x = c(k)
    return f'({x})'
print('''use std::cell::Cell;
fn n(g: &Cell<u32>, k: u32) -> u32 { g.set(g.get().wrapping_mul(31).wrapping_add(k)); k }
#[derive(Debug, Clone, Copy, Default)] pub struct S { a: u32, b: u32, c: [u32; 3] }
fn up(x: &mut u32) -> u32 { *x += 1; *x } fn three(a: u32, b: u32, c: u32) -> u32 { a.wrapping_mul(100).wrapping_add(b.wrapping_mul(10)).wrapping_add(c) } impl S { fn add(&mut self, k: u32) -> u32 { self.a = self.a.wrapping_add(k); self.a } fn get(self, k: u32) -> u32 { self.a.wrapping_add(k) } }
pub trait Num: Copy + std::ops::Add<Output = Self> + std::ops::Mul<Output = Self> + PartialOrd { const ONE: Self; const W: u32; fn wide(self) -> u64; fn cut(x: u64) -> Self; }
macro_rules! num { ($($t:ty),*) => { $(impl Num for $t { const ONE: Self = 1; const W: u32 = <$t>::BITS; fn wide(self) -> u64 { self as u64 } fn cut(x: u64) -> Self { x as $t } })* } } num!(u8, i8, u16, i32, u32, u64);
fn gener<A: Num>(a: A, b: A) -> u64 { let c = a * b + A::ONE; if c > a { c.wide() >> (A::W / 4) } else { A::cut(b.wide() << 3).wide() } } const fn cf<const N: usize>(x: u32) -> u32 { let mut i = 0; let mut s = x; while i < N { s = s.wrapping_mul(x) ^ i as u32; i += 1; } s }''')
def order():
    # An operand that changes `x`, `s` or `v` beside ones that read them.
    o = lambda: c(['x', 's.a', 'up(&mut x)', 'up(&mut s.a)', f's.add({r.randint(1, 9)})', '({ x += 2; x })', 'n(g, x)', 'v[(x % 3) as usize]', '({ v[0] += 5; v[0] })', 'v[1]', 's.b', f'{r.randint(0, 9)}', '({ s = S { a: x, ..s }; s.b })', 'g.get() % 7', 'v.len() as u32'])
    a, b, d = o(), o(), o(); k = r.randint(0, 9)
    return c([f't = three({a}, {b}, {d});', f't = t.wrapping_add({a} * 3 + {b} - {d} / 2);', f's = S {{ b: {a}, a: {b}, c: [{d}, x, s.a] }};', f't ^= S {{ c: [{a}, {b}, {d}], ..s }}.c.iter().sum::<u32>();', f'let y = ({a}, {b}, {d}); t = t.wrapping_mul(7).wrapping_add(y.0 * 100 + y.1 * 10 + y.2);', f'let y = [{a}, {b}, {d}]; t = t.wrapping_add(y[0] * 9 + y[1] * 3 + y[2]);', f'v[({a} % 3) as usize] = {b};', f'v[({a} % 3) as usize] += {b};', f's.c[({a} % 3) as usize] ^= {b} + {d};', f'x += {a} * {b};', f's.a += {{ let y = {a}; y + {b} }};', f't = s.get({a}).wrapping_add({b});', f'if {a} < {b} && {d} > {k} {{ t += 1; }} else if {b} == {a} || {d} < 5 {{ t += 20; }}', f'for i in {a} % 4..{b} % 9 {{ x += 1; t = t.wrapping_mul(3).wrapping_add(i + v.len() as u32); if t % 11 == 3 {{ break; }} }}', f'let mut i = 0; while i < {a} % 6 {{ i += 1; t = t.wrapping_add(i * {b}); }}', f'for i in 0..v.len() {{ if i == 1 {{ v.push({a}); }} t = t.wrapping_add(v[i]); }}', f'for i in (x % 3..={b} % 8).rev() {{ x += i; t ^= {d}; }}', f'match {a} % 4 {{ 0 => t += {b}, y if y > {d} => t += y, y => x += y }}', f'let y = v[(x % 3) as usize..].iter().map(|z| z + s.a).sum::<u32>(); t = t.wrapping_add(y + {a});', f't = t.wrapping_add(std::mem::replace(&mut x, {b}) * 10 + x);', f'(x, s.a) = ({a}, {b}); t = t.wrapping_add(x * 7 + s.a);', f'v.push({a}); let y = v.pop().unwrap() + {b}; t = t.wrapping_add(y);', f'v.insert(({a} % 3) as usize, {b}); v.truncate(5);', f't = v.iter().fold({a}, |y, z| y.wrapping_mul(3) ^ z).wrapping_add({b});', f'let y = &mut v[({a} % 3) as usize]; *y = y.wrapping_mul(3) + {k}; t += *y % 100;'])
for k in range(70):
    q = r.random()
    if q < 0.45:
        t = c(T); u = c(T)
        print(f'fn u{k}(a: {t}, b: {u}, d: i32) -> {t} {{ {e(t, 3, [("a", t), ("b", u), ("d", "i32")])} }}')
        print(f'pub fn c_l{k}() -> String {{ format!("{{}} {{}} {{}}", u{k}({lit(t)}, {lit(u)}, {lit("i32")}), u{k}({lit(t)}, {lit(u)}, {lit("i32")}), u{k}({lit(t)}, {lit(u)}, {lit("i32")})) }}')
    elif q < 0.6:
        t = c(T)
        print(f'const C{k}: {t} = {lit(t)}; const fn f{k}(a: {t}) -> {t} {{ a.wrapping_mul(C{k}) ^ (a >> {r.randint(0, 7)}) }} static A{k}: [{t}; 4] = [f{k}({lit(t)}), f{k}(C{k}), C{k}.wrapping_add(1), !C{k}];')
        print(f'pub fn c_l{k}() -> String {{ format!("{{:?}} {{}} {{}} {{}}", A{k}, f{k}({lit(t)}), cf::<{r.randint(0, 6)}>({r.randint(0, 99999)}), gener::<{c(["u8", "i8", "u16", "i32", "u32", "u64"])}>({r.randint(0, 11)}, {r.randint(0, 11)})) }}')
    else:
        print(f'fn u{k}(g: &Cell<u32>, mut x: u32, mut v: Vec<u32>) -> String {{ let mut s = S {{ a: 3, b: 4, c: [1, 2, 3] }}; let mut t = 0u32; {" ".join(order() for _ in range(r.randint(1, 4)))} format!("{{t}} {{x}} {{s:?}} {{v:?}} {{}}", g.get()) }}')
        print(f'pub fn c_l{k}() -> String {{ let g = Cell::new(0); let a = u{k}(&g, {r.randint(0, 9)}, vec![4, 1, 7]); let b = u{k}(&g, {r.randint(0, 9)}, vec![2, 2, 9, 5]); format!("{{a}} {{b}}") }}')

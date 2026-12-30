# Iterators whose items show when they are made: adapters, two sources, both ends, early exits.
import random, sys
r = random.Random(int(sys.argv[1]) * 15485863)
c = r.choice
print('''use std::{cell::Cell, collections::*};
fn n(g: &Cell<u64>, k: i32) -> i32 { g.set(g.get().wrapping_mul(131).wrapping_add(k as u64)); k }
fn ok(g: &Cell<u64>, k: i32) -> Result<i32, String> { n(g, k); if k % 5 == 4 { Err(format!("e{k}")) } else { Ok(k) } }''')
i = lambda: r.randint(0, 5)
def source(d=2):
    k = r.randrange(16)
    if d and k < 3: return f'{chain(d - 1)}.zip({chain(d - 1)}).map(|(x, y)| n(g, x * 3 + y))'
    if d and k == 3: return f'{chain(d - 1)}.chain({chain(d - 1)})'
    if d and k == 4: return f'{chain(d - 1)}.flat_map(|x| (0..x % 3).map(move |y| n(g, x + y)))'
    if d and k == 5: return f'{chain(d - 1)}.enumerate().map(|(x, y)| x as i32 + y)'
    return c(['v.iter().copied()', 'v.iter().map(|x| n(g, *x))', 'w.iter().map(|x| *x + 1)', f'({i()}..{i() + 3}).map(|x| n(g, x))', f'(0..{i()})', 'v.chunks(2).map(|x| x.iter().sum::<i32>())',
              'v.windows(2).map(|x| n(g, x[0] - x[1]))', 'v.iter().zip(&w).map(|(x, y)| x * y)', 'q.iter().copied()', 'm.values().copied()', 'm.iter().map(|(x, y)| n(g, x + y))', 'Some(4).into_iter()',
              's.bytes().map(|x| n(g, x as i32 & 7))', 's.chars().map(|x| x as i32 % 6)', '[3, 1, 2].into_iter()', 'v.split(|x| *x == 2).map(|x| x.len() as i32)'])
def chain(d=2):
    s = source(d)
    for _ in range(c([0, 1, 1, 2])):
        s += c([f'.filter(|x| n(g, *x) % 2 == {i() % 2})', f'.take({i()})', f'.skip({i() % 3})', '.rev()', f'.step_by({i() % 3 + 1})', f'.take_while(|x| n(g, *x) < {i() + 2})', f'.skip_while(|x| *x < {i()})',
                f'.map(|x| n(g, x + {i()}))', f'.filter_map(|x| if x > {i()} {{ Some(n(g, x)) }} else {{ None }})', '.inspect(|x| { n(g, *x + 9); })', f'.scan({i()}, |a, x| {{ *a += x; if *a > 20 {{ None }} else {{ Some(*a) }} }})',
                f'.map_while(|x| if x < 6 {{ Some(x * 2) }} else {{ None }})', '.fuse()', '.peekable()'])
    return s
def use():
    a, b = chain(), chain(1)
    return c([f't = {a}.sum();', f't = {a}.count() as i32;', f'let y: Vec<i32> = {a}.collect(); t = y.len() as i32; o = format!("{{y:?}}");', f'for x in {a} {{ if x == {i()} {{ continue; }} t += x; if t > {i() * 4} {{ break; }} }}',
              f'let mut z = {a}; if let Some(x) = z.next() {{ t = x; n(g, 50); }} t += z.next().unwrap_or(7); o = format!("{{:?}}", z.next());', f'let mut z = {a}; o = format!("{{:?}}", (z.next(), z.next_back(), z.next()));',
              f't = {a}.fold(1, |a, x| a * 3 + x);', f't = {a}.position(|x| x == {i()}).map_or(-1, |x| x as i32);', f'o = format!("{{:?}}", {a}.max());', f'o = format!("{{:?}}", {a}.min_by_key(|x| n(g, x % 3)));',
              f't = {a}.any(|x| n(g, x) > {i()}) as i32;', f't = {a}.all(|x| x < {i() + 3}) as i32;', f'o = format!("{{:?}}", {a}.find(|x| *x > {i()}));', f't = {a}.eq({b}) as i32;', f'o = format!("{{:?}}", {a}.cmp({b}));', f't = {a}.lt({b}) as i32;',
              f'let y: Result<Vec<i32>, String> = {a}.map(|x| ok(g, x)).collect(); o = format!("{{y:?}}");', f'let y: Option<i32> = {a}.map(|x| (x != {i()}).then_some(x)).sum(); o = format!("{{y:?}}");', f'o = format!("{{:?}}", {a}.last());', f'o = format!("{{:?}}", {a}.nth({i() % 3}));',
              f'let (x, y): (Vec<i32>, Vec<i32>) = {a}.partition(|x| x % 2 == 0); o = format!("{{x:?}} {{y:?}}");', f'let (x, y): (Vec<i32>, Vec<i32>) = {a}.map(|x| (x, n(g, x + 1))).unzip(); o = format!("{{x:?}} {{y:?}}");', f'let mut y = vec![9]; y.extend({a}); o = format!("{{y:?}}");',
              f'let y: BTreeSet<i32> = {a}.collect(); o = format!("{{y:?}}");', f'let mut z = {a}.peekable(); while let Some(x) = z.next() {{ if z.peek() == Some(&x) {{ t += 9; }} t += x; if t > 25 {{ break; }} }}', f'o = format!("{{:?}}", {a}.try_fold({i()}i32, |a, x| {{ n(g, a); if x == 4 {{ None }} else {{ Some(a + x) }} }}));',
              f'{a}.for_each(|x| t = t * 2 + x);', f'let mut y = [1; 4]; for (x, z) in y.iter_mut().zip({a}) {{ *x += z; }} o = format!("{{y:?}}");', f't = {a}.reduce(|a, x| n(g, a - x)).unwrap_or(8);', f'o = format!("{{:?}}", {a}.rev().next());'])
for k in range(90):
    print(f'pub fn c_l{k}() -> String {{ let g = &Cell::new(0); let v = vec![{", ".join(str(i()) for _ in range(i()))}]; let v: Vec<i32> = v; let w = [{i()}, {i()}, 2]; let mut q = VecDeque::new(); q.push_back({i()}); q.push_front(1); let m = BTreeMap::from([({i()}, 2), (7, {i()})]); let s = "ab c"; let mut t: i32 = 0; let mut o = String::new(); {use()} format!("{{t}} {{o}} {{}}", g.get()) }}')

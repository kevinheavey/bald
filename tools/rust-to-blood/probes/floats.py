# Floating point numbers, and `Ordering`, `Duration` and tuples, which compare in ways of their own.
import random, sys
r = random.Random(int(sys.argv[1]) * 15485863)
c = r.choice
V = {'f64': ['0.0', '-0.0', '1.0', '-1.5', '0.1', '0.5', '2.5', '-2.5', '3.5', '1e300', '1e-310', '16777217.0', '255.5', '256.0', '4294967296.0', '1.8446744073709552e19', '-129.0', 'f64::NAN', 'f64::INFINITY', 'f64::NEG_INFINITY', 'f64::MAX', 'f64::MIN_POSITIVE', 'f64::EPSILON', '9007199254740993.0', '0.3'], 'f32': ['0.0', '-0.0', '1.0', '-1.5', '0.1', '0.5', '2.5', '3.5', '1e38', '1e-40', '16777216.0', '255.5', '-129.0', 'f32::NAN', 'f32::INFINITY', 'f32::NEG_INFINITY', 'f32::MAX', '0.3', '4294967296.0']}
def e(t, d):
    if d == 0: return f'({c(V[t])} as {t})' if r.random() < 0.8 else c(['a', 'b'])
    a, b, u = e(t, d - 1), e(t, d - 1), 'f32' if t == 'f64' else 'f64'
    return '(' + c([f'{a} + {b}', f'{a} - {b}', f'{a} * {b}', f'{a} / {b}', f'{a} % {b}', f'-{a}', f'{a}.min({b})', f'{a}.max({b})', f'{a}.abs()', f'{e(u, d - 1)} as {t}', f'{a} as {c(["i32", "u8", "i64", "u64", "u32"])} as {t}', f'{c(["u64::MAX", "i64::MIN", "16777217u32", "255u8", "9007199254740993i64", "u32::MAX"])} as {t}', f'if {a} < {b} {{ {a} }} else {{ {b} }}', f'[{a}, {b}].iter().sum::<{t}>()', f'[{a}, {b}].into_iter().fold(0.0, {t}::max)']) + ')'
def end(x, y, t):
    return c([f'{x}.to_bits()', f'{x}.to_bits()', f'{x} as i32', f'{x} as u8', f'{x} as u64', f'{x} as i64', f'{x} == {y}', f'{x} < {y}', f'{x} >= {y}', f'!({x} > {y})', f'{x} != {y}', f'{x}.partial_cmp(&{y})', f'{x}.total_cmp(&{y})', f'{x}.is_nan()', f'{x}.is_finite()', f'{x}.is_sign_negative()', f'{x}.is_infinite()', f'({x}, 1) < ({y}, 0)', f'({x}, 1).partial_cmp(&({y}, 0))', f'Some({x}) < Some({y})', f'[{x}] == [{y}]', f'Some({x}) == Some({y})', f'{x}.to_le_bytes()'])
O = ['Ordering::Less', 'Ordering::Equal', 'Ordering::Greater']
def order():
    x, y = r.randint(0, 2), r.randint(0, 2)
    p = lambda: c([f'({r.randint(0, 1)}, "{c("ab")}")', f'({r.randint(0, 1)}, "{c("ab")}")'])
    d = lambda: c([f'Duration::from_millis({r.randint(0, 5000)})', f'Duration::new({r.randint(0, 2)}, {c([0, 1, 999999999, 1500000000])})', f'Duration::from_micros({c([0, 1, 1500, 2000001])})', 'Duration::ZERO', 'Duration::from_nanos(77)'])
    return c([f'{c(O)}.then({c(O)})', f'{c(O)}.reverse()', f'{c(O)}.is_{c(["lt", "le", "gt", "ge", "eq", "ne"])}()', f'{c(O)} as i32', f'{c(O)}.then_with(|| {c(O)})', f'{p()}.cmp(&{p()})', f'{p()} < {p()}', f'{p()}.max({p()})', f'Reverse({x}) < Reverse({y})', f'Some({x}).cmp(&None)', f'Some({x}) > None', f'Ok::<i32, i32>({x}) < Err({y})', f'[{x}, {y}] < [{y}, {x}]', f'({x}, Reverse({y})).cmp(&({x}, Reverse({x})))', f'vec![{x}] < vec![{x}, {y}]', f'"a{x}" < "a{y}"', f'{d()} < {d()}', f'({d()} + {d()}).as_nanos()', f'{d()}.checked_sub({d()}).map(|d| d.as_micros())', f'{d()}.as_secs()', f'{d()}.subsec_millis()', f'{d()}.saturating_sub({d()}).as_millis()', f'({d()} * {x}).subsec_nanos()', f'({d()} / {y + 1}).as_nanos()', f'{d()}.as_secs_f64().to_bits()', f'{d()}', f'{d()}.is_zero()', f'std::cmp::max_by_key({x}, {y}, |z| z % 2)', f'({x}, {y}).min(({y}, {x}))', f'{x}.clamp(1, 2)', f'true.cmp(&{c(["true", "false"])})', f'() == ()', f'\'a\'.partial_cmp(&\'{c("ab")}\')'])
print('use std::cmp::{Ordering, Reverse}; use std::time::Duration;')
for k in range(150):
    if r.random() < 0.65:
        t = c(['f32', 'f64'])
        print(f'fn f{k}(a: {t}, b: {t}) -> String {{ let x: {t} = {e(t, 2)}; let y: {t} = {e(t, 1)}; format!("{{:?}}", {end("x", "y", t)}) }}')
        print(f'pub fn c_{k}() -> String {{ f{k}({c(V[t])}, {c(V[t])}) + &f{k}({c(V[t])}, {c(V[t])}) }}')
    else:
        print(f'pub fn c_{k}() -> String {{ format!("{{:?}}", {order()}) }}')

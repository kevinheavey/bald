# Unary operators before numbers, casts and calls, which bind in another order in Blood.
import random, sys
r = random.Random(int(sys.argv[1]))
X = ["2i32", "2", "(-2i32)", "x", "(-x)", "7i64 as i32", "(x + 1)", "5u8 as i32", "K", "(-K)", "x.abs()", "2i32.abs()", "300i32 as u8 as i32", "(2.5f64 as i32)", "!2", "(x as i64 as i32)", "'a' as i32", "true as i32", "1 << 3", "200u8 as i8 as i32", "if x > 2 { 3 } else { x }"]
F = ["-({}).pow(2)", "-(({}).pow(2))", "-({}).max(5)", "-({}).min(1)", "-(({}) as i64) as i32", "-({}).wrapping_add(3)", "(-({})).wrapping_neg()", "({}).wrapping_neg()", "!({}).pow(2)", "!(({}) as i16) as i32", "-({}).rem_euclid(3)", "-(({}) % 3)", "-({}) % 3", "(-({})) % 3", "-({}) / 2", "-(({}) / 2)", "-({}) >> 1", "-(({}) >> 1)", "!({}) & 1", "-({}) as u8 as i32", "(-({})) as u8 as i32", "-(({}) as u8 as i32)", "-({}).abs()", "(-({})).abs()", "(-({})).pow(2)", "1 - -({}).pow(2)", "1 - (2 - ({}))", "8 / (4 / ({}).max(1))", "2 * (3 + ({})) as i32", "(({}) as u32 >> 28) as i32", "(({}) >> 1 << 1) + (1 << (2 + 1))", "-({}).cmp(&1).is_gt().then_some(4).unwrap_or(9)", "-({}).signum()", "- -({})", "!!({})", "-!({})", "!-({})", "-(({}) as f64 * 1.5) as i32", "(-({}) as f64).to_bits().count_ones() as i32", "(-(({}) as f64)) as i32", "-(({}) as f32) as i32", "({}) - ({})", "({}) * -({})", "1 - ({}) - 1", "({}) ^ ({}) & 3 | 4", "-({}) as i64 as u32 as i32", "(({}) < 3) as i32 - ((({}) & 2) == 2) as i32"]
for k, (x, f) in enumerate(r.sample([(x, f) for x in X for f in F], 250)):
    e = f.replace("{}", x).replace("K", f"K{k}")
    print(f'fn f{k}(x: i32) -> i32 {{ const K{k}: i32 = 2; {e} }}')
    print(f'pub fn c_{k}() -> String {{ format!("{{:?}} {{:?}} {{:?}}", f{k}(2), f{k}(-3), f{k}(7)) }}')

# Functions of the standard library on texts, characters, bytes and numbers, with inputs at the edges.
import random, sys
r = random.Random(int(sys.argv[1]) * 999331)
c = r.choice
T = ['""', '"a"', '"abc"', '" a  b "', '"\\tx\\n y\\r\\n"', '"a,b,,c,"', '",,"', '"é"', '"aéßb"', '"日本 x"', '"𝄞a𝄞"', '"0012"', '"-7"', '"+5"', '"256"', '"0x1F"', '"aXbXc"', '"a::b::"', '"::"', '"aaa"', '"ab\\nc\\n\\nd"', '"\\r\\n"', '"a\\rb"', '"K\\u{212a}ſ"', '"İi"', '"\\u{a0}x\\u{2003}"', '"1_000"', '" 12"', '"99999999999999999999"', '"tRuE"', '"true"', '"\\0a"', '"a=b=c"', '"x\\"y\\\\z"', '"\\u{85}q\\u{b}"']
C = ["'a'", "','", "'é'", "' '", "'b'", "'X'", "'\\n'", "'𝄞'", "'0'", "'9'", "'ß'", "'Z'", "'\\u{a0}'", "'='", "'\\0'", "'\\u{7f}'", "'İ'"]
P = lambda: c([c(C), c(['"a"', '","', '"::"', '""', '"b"', '"é"', '"aa"', '"\\n"', '"X"']), '|x: char| x.is_ascii_digit()', 'char::is_whitespace', "[',', 'b']", '|x: char| x > \'b\''])
Q = lambda: c([c(C), '"a"', '","', '"::"', '"aa"', '"b"'])
n = lambda: r.randint(0, 6)
v = lambda x: f'{x}.collect::<Vec<_>>()'
def text(): return c(T)
def form():
    s, p, k = text(), P(), n()
    q = Q()
    return c([
        v(f'{s}.split({p})'), v(f'{s}.splitn({k}, {p})'), v(f'{s}.rsplitn({k}, {q})'), v(f'{s}.rsplit({q})'), v(f'{s}.split_terminator({q})'), v(f'{s}.split_inclusive({p})'), f'{s}.split_once({q})', f'{s}.rsplit_once({q})',
        v(f'{s}.split_whitespace()'), v(f'{s}.split_ascii_whitespace()'), v(f'{s}.lines()'), v(f'{s}.chars().rev()'), v(f'{s}.char_indices()'), v(f'{s}.bytes()'), v(f'{s}.matches({q})'), v(f'{s}.match_indices({q})'), v(f'{s}.rmatch_indices({q})'),
        f'{s}.find({p})', f'{s}.rfind({p})', f'{s}.contains({p})', f'{s}.starts_with({p})', f'{s}.ends_with({q})', f'{s}.strip_prefix({p})', f'{s}.strip_suffix({q})', f'{s}.trim()', f'{s}.trim_start()', f'{s}.trim_end()', f'{s}.trim_matches({c(C)})', f'{s}.trim_start_matches({p})', f'{s}.trim_end_matches({q})',
        f'{s}.replace({q}, {text()})', f'{s}.replacen({q}, "-", {k})', f'{s}.repeat({k})', f'{s}.to_uppercase()', f'{s}.to_lowercase()', f'{s}.to_ascii_uppercase()', f'{s}.eq_ignore_ascii_case({text()})', f'{s}.is_char_boundary({k})', f'{s}.get({k}..)', f'{s}.get(..{k})', f'{s}.get({k}..{n()})', f'{s}.split_at_checked({k})', f'{s}.len()', f'{s}.chars().count()', f'{s}.chars().nth({k})', f'{s}.chars().last()', f'{s}.cmp({text()})', f'{s} < {text()}', f'{s}.is_ascii()', f'&{s}[{k}..]', f'&{s}[..{k}]', f'{s}.split_at({k})',
        *[f'{s}.parse::<{t}>().is_ok()' for t in ('u8', 'i32', 'u64', 'bool', 'char')], *[f'{s}.parse::<{t}>().ok()' for t in ('u8', 'i8', 'i64', 'u64', 'usize', 'bool', 'char', 'u16')], f'u32::from_str_radix({s}, {c([2, 8, 10, 16, 36])}).ok()', f'i64::from_str_radix({s}, 16).ok()',
        f'{s}.escape_debug().to_string()', f'{s}.escape_default().to_string()', f'format!("{{:?}}", {s})', f'format!("{{:>6}}|{{:<4}}|{{:^7}}|{{:.2}}|{{:*^9.3}}", {s}, {s}, {s}, {s}, {s})', f'format!("{{:>1$}}|{{:?}}", {s}, {k})',
        f'{{ let mut x = String::from({s}); x.insert({k}, {c(C)}); x }}', f'{{ let mut x = String::from({s}); x.insert_str({k}, "é!"); x }}', f'{{ let mut x = String::from({s}); let y = x.remove({k}); (x, y) }}', f'{{ let mut x = String::from({s}); let y = x.pop(); (x, y) }}', f'{{ let mut x = String::from({s}); x.truncate({k}); x }}', f'{{ let mut x = String::from({s}); x.retain(|y| y != {c(C)}); x }}', f'{{ let mut x = String::from({s}); let y = x.split_off({k}); (x, y) }}', f'{{ let mut x = String::from({s}); let y: String = x.drain(..{k}).collect(); (x, y) }}', f'{{ let mut x = String::from({s}); x.replace_range({k}..{n()}, "ZZ"); x }}', f'{{ let mut x = String::from({s}); x.extend([{c(C)}, {c(C)}]); x }}',
        f'String::from_utf8_lossy(&{s}.as_bytes()[{k}..]).into_owned()', f'std::str::from_utf8(&{s}.as_bytes()[{k}..]).is_ok()', f'std::str::from_utf8(&{s}.as_bytes()[..{k}]).ok()', f'{s}.as_bytes().first()', v(f'{s}.as_bytes().chunks({k + 1}).map(|x| x.len())'), v(f'{s}.encode_utf16()'),
    ])
def char():
    a, b = c(C), c(C)
    return c([*[f'{a}.{m}()' for m in ('is_alphabetic', 'is_numeric', 'is_alphanumeric', 'is_whitespace', 'is_control', 'is_uppercase', 'is_lowercase', 'is_ascii_punctuation', 'is_ascii_graphic', 'is_ascii_hexdigit', 'is_ascii_control', 'is_ascii_whitespace', 'to_ascii_uppercase', 'to_ascii_lowercase', 'len_utf8', 'len_utf16', 'is_ascii')], f'{a}.to_digit({c([2, 10, 16, 36])})', f'{a} as u32', f'{a} as u8', f'char::from_u32({c([0x41, 0xd800, 0x10ffff, 0x110000, 0xe9])})', f'char::from_digit({r.randint(0, 40)}, {c([10, 16, 36])})', f'{a}.to_uppercase().collect::<String>()', f'{a}.to_lowercase().to_string()', f'{a}.cmp(&{b})', f'({a}..={b}).count()', f'{a}.escape_default().to_string()', f'{a}.escape_unicode().to_string()', f'format!("{{:?}}{{}}", {a}, {b})', f'({a} as u8).{c(["is_ascii_alphabetic", "is_ascii_digit", "to_ascii_lowercase", "is_ascii_whitespace", "is_ascii_punctuation"])}()', f'u8::try_from({a}).ok()', f'(({a} as u8) ^ 0x20) as char', f'{a}.eq_ignore_ascii_case(&{b})'])
def number():
    t = c(['u8', 'i8', 'u16', 'i32', 'u32', 'i64', 'u64', 'usize'])
    lo, hi = (0, 2 ** int(t[1:].replace('size', '64')) - 1) if t[0] == 'u' else (-2 ** (int(t[1:]) - 1), 2 ** (int(t[1:]) - 1) - 1)
    x = lambda: f'({c([lo, hi, 0, 1, 7, 10, 42, hi // 2, lo + 1, hi - 1, r.randint(0, 127), max(lo, -9)])} as {t})'
    y = r.randint(1, 9)
    spec = c(['', '?', '5', '<5', '^7', '05', '+', '+05', 'x', '#x', '#06x', 'X', 'o', 'b', '#b', '#010b', '08x', '>8x', '*<6', '#?', '#o', '#X', '-^9', '2', '02X', 'e' if 0 else 'x'])
    return c([f'format!("{{:{spec}}}", {x()})', f'format!("{{:{spec}}}", {x()})', f'format!("{{:0>1$}}|{{0:>w$}}", {x()}, {y}, w = {y + 2})', f'{x()}.to_string().len()', f'{x()}.checked_{c(["add", "sub", "mul", "div", "rem"])}({x()})', f'{x()}.checked_{c(["shl", "shr"])}({c([0, 7, 8, 31, 32, 63, 64])})', f'{x()}.checked_neg()', f'{x()}.checked_pow({y})', f'{x()}.saturating_mul({x()})', f'{x()}.overflowing_{c(["add", "sub", "mul"])}({x()})', f'{x()}.checked_ilog2()', f'{x()}.checked_ilog10()', f'{x()}.isqrt()' if t[0] == 'u' else f'{x()}.checked_abs()', f'{x()}.{c(["leading_ones", "trailing_ones", "count_zeros", "reverse_bits", "to_le_bytes", "to_be_bytes"])}()', f'{x()}.clamp({t}::MIN, {y})', f'{x()}.checked_next_multiple_of({y})' if t[0] == 'u' else f'{x()}.div_euclid({y})', f'{x()}.checked_rem_euclid({x()})', f'{x()}.checked_next_power_of_two()' if t[0] == 'u' else f'{x()}.is_negative()', f'{x()}.cmp(&{x()})', f'{t}::from_str_radix("{c(["-1", "7f", "+7", "", "-", "zz", "10"])}", {c([10, 16, 36])}).ok()', f'({x()}..={x()}).contains(&{x()})', f'{x()}.pow({c([0, 1, 2])})', f'{x()} / {x()}', f'{x()} % {x()}', f'{x()} << ({c([0, 1, 7, 8, 32, 63])} as u32 & 7)', f'std::num::NonZero::new({x()}).map(|x| x.get())'])
print('use std::collections::*;\n#[inline(never)] fn id<A>(a: A) -> A { a }')
for k in range(150):
    e = c([form, form, form, char, number, number])()
    print(f'pub fn c_{k}() -> String {{ format!("{{:?}}", {e}) }}')

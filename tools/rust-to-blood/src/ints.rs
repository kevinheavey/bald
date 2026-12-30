//! Integer methods that Blood lacks or defines differently, written out for
//! the types that use them.
use crate::exprs::Cx;
use crate::tr::{FnOut, R};
use std::collections::BTreeSet;

fn width(t: &str) -> u32 {
    t[1..].parse().unwrap()
}

fn unsigned(t: &str) -> String {
    format!("u{}", &t[1..])
}

/// Parameters, result and body of a method for the type `t`.
fn template(method: &str, t: &str) -> Option<(String, String, String)> {
    let signed = t.starts_with('i');
    let bits = width(t);
    let u = unsigned(t);
    let two = format!("a: {t}, b: {t}");
    let one = format!("a: {t}");
    let option = format!("Option<{t}>");
    let counted = match (signed, bits) {
        (true, 32) => "a.to_u32().leading_zeros()".into(),
        (false, 32) => "a.leading_zeros()".into(),
        (true, _) => format!("a.to_{u}().leading_zeros().to_u32()"),
        _ => "a.leading_zeros().to_u32()".to_owned(),
    };
    let min = format!("std.{t}.MIN");
    let max = format!("std.{t}.MAX");
    let same = t.to_owned();
    let bytes = bits / 8;
    let to_u8 = |text: String| if t == "u8" { text } else { format!("({text}).to_u8()") };
    let array = |big: bool| {
        let parts: Vec<_> = (0..bytes)
            .map(|i| if big { bytes - 1 - i } else { i })
            .map(|i| to_u8(if i == 0 { "a".to_owned() } else { format!("a >> {}", i * 8) }))
            .collect();
        format!("[{}]", parts.join(", "))
    };
    let join = |big: bool| {
        let parts: Vec<_> = (0..bytes)
            .map(|i| {
                let at = if big { bytes - 1 - i } else { i };
                let part = if u == "u8" { format!("b[{at}]") } else { format!("b[{at}].to_{u}()") };
                if i == 0 { part } else { format!("({part} << {})", i * 8) }
            })
            .collect();
        let text = parts.join(" | ");
        if signed { format!("({text}).to_{t}()") } else { text }
    };
    let made = |params: String, result: String, body: String| Some((params, result, body));
    match method {
        "min" => made(two, same, "if b < a { b } else { a }".into()),
        "max" => made(two, same, "if a > b { a } else { b }".into()),
        "clamp" => made(
            format!("a: {t}, low: {t}, high: {t}"),
            same,
            "if low > high { rs.panic<()>(\"assertion failed: min <= max\") }\nif a < low { low } else if a > high { high } else { a }".into(),
        ),
        "checked_add" if signed => made(two, option, "let s = a + b\nif (b < 0) != (s < a) { .None } else { .Some(s) }".into()),
        "checked_add" => made(two, option, "let s = a + b\nif s < a { .None } else { .Some(s) }".into()),
        "checked_sub" if signed => made(two, option, "let s = a - b\nif (b > 0) != (s < a) { .None } else { .Some(s) }".into()),
        "checked_sub" => made(two, option, "if a < b { .None } else { .Some(a - b) }".into()),
        "checked_mul" => made(two, option, "(try a.checked_mul(b)).ok()".into()),
        "checked_div" | "checked_rem" => {
            let op = if method == "checked_div" { "/" } else { "%" };
            let edge = if signed { format!(" || a == {min} && b == -1") } else { String::new() };
            made(two, option, format!("if b == 0{edge} {{ .None }} else {{ .Some(a {op} b) }}"))
        }
        "wrapping_div" if signed => made(two, same, "if b == -1 { -a } else { a / b }".into()),
        "wrapping_rem" if signed => made(two, same, "if b == -1 { 0 } else { a % b }".into()),
        "checked_neg" if signed => made(one, option, format!("if a == {min} {{ .None }} else {{ .Some(-a) }}")),
        "checked_neg" => made(one, option, "if a == 0 { .Some(0) } else { .None }".into()),
        "checked_shl" | "checked_shr" => {
            let op = if method == "checked_shl" { "<<" } else { ">>" };
            let n = if t == "u32" { "n".to_owned() } else { format!("n.to_{t}()") };
            made(format!("a: {t}, n: u32"), option, format!("if n >= {bits} {{ .None }} else {{ .Some(a {op} {n}) }}"))
        }
        "overflowing_add" | "overflowing_sub" | "overflowing_mul" => {
            let (op, name) = match method {
                "overflowing_add" => ("+", "checked_add"),
                "overflowing_sub" => ("-", "checked_sub"),
                _ => ("*", "checked_mul"),
            };
            made(two, format!("({t}, bool)"), format!("(a {op} b, (try a.{name}(b)).ok() is .None)"))
        }
        "saturating_add" => made(two, same, "a.saturating_add(b)".into()),
        // Blood has it for the wide types alone.
        "saturating_sub" if t == "u8" || t == "u16" => made(two, same, "if a < b { 0 } else { a - b }".into()),
        "saturating_sub" if t == "i8" || t == "i16" => made(
            two,
            same,
            format!("if (try a.checked_sub(b)).ok() is .Some(d) {{ d }} else if b > 0 {{ {min} }} else {{ {max} }}"),
        ),
        "saturating_sub" => made(two, same, "a.saturating_sub(b)".into()),
        "saturating_mul" => made(two, same, "a.saturating_mul(b)".into()),
        "pow" => made(
            format!("a: {t}, n: u32"),
            same,
            format!("let result: {t} = 1\nlet base = a\nlet left = n\nwhile left > 0 {{\nif left & 1 == 1 {{ result *= base }}\nbase *= base\nleft >>= 1\n}}\nresult"),
        ),
        "checked_pow" => made(
            format!("a: {t}, n: u32"),
            option,
            format!("let result: {t} = 1\nfor _i in 0..n {{\nlet .Some(next) = (try result.checked_mul(a)).ok() else {{ return .None }}\nresult = next\n}}\n.Some(result)"),
        ),
        "saturating_pow" if !signed => made(
            format!("a: {t}, n: u32"),
            same,
            format!("let result: {t} = 1\nfor _i in 0..n {{\nlet .Some(next) = (try result.checked_mul(a)).ok() else {{ return {max} }}\nresult = next\n}}\nresult"),
        ),
        "abs_diff" if signed => made(two, u.clone(), format!("if a < b {{ (b - a).to_{u}() }} else {{ (a - b).to_{u}() }}")),
        "abs_diff" => made(two, same, "if a < b { b - a } else { a - b }".into()),
        "div_ceil" if !signed => made(two, same, "let q = a / b\nif a % b == 0 { q } else { q + 1 }".into()),
        "next_multiple_of" if !signed => made(two, same, "let r = a % b\nif r == 0 { a } else { a + (b - r) }".into()),
        "checked_next_multiple_of" if !signed => {
            made(two, option, "if b == 0 { return .None }\nlet r = a % b\nif r == 0 { return .Some(a) }\nlet s = a + (b - r)\nif s < a { .None } else { .Some(s) }".into())
        }
        "is_multiple_of" => made(two, "bool".into(), "if b == 0 { a == 0 } else { a % b == 0 }".into()),
        "is_power_of_two" => made(one, "bool".into(), "a != 0 && a & (a - 1) == 0".into()),
        "next_power_of_two" => made(one, same, format!("if a <= 1 {{ 1 }} else {{ ({max} >> (a - 1).leading_zeros()) + 1 }}")),
        "checked_next_power_of_two" => made(
            one,
            option,
            format!("if a <= 1 {{ return .Some(1) }}\nlet p = ({max} >> (a - 1).leading_zeros()) + 1\nif p == 0 {{ .None }} else {{ .Some(p) }}"),
        ),
        "ilog2" => made(one, "u32".into(), format!("if a <= 0 {{ rs.panic<()>(\"argument of integer logarithm must be positive\") }}\n{} - {counted}", bits - 1)),
        "checked_ilog2" => made(one, "Option<u32>".into(), format!("if a <= 0 {{ .None }} else {{ .Some({} - {counted}) }}", bits - 1)),
        "ilog10" => made(one, "u32".into(), "if a <= 0 { rs.panic<()>(\"argument of integer logarithm must be positive\") }\nlet n: u32 = 0\nlet left = a / 10\nwhile left > 0 {\nn += 1\nleft /= 10\n}\nn".into()),
        "checked_ilog10" => made(one, "Option<u32>".into(), "if a <= 0 { return .None }\nlet n: u32 = 0\nlet left = a / 10\nwhile left > 0 {\nn += 1\nleft /= 10\n}\n.Some(n)".into()),
        "rem_euclid" if signed => made(two, same, "let r = a % b\nif r < 0 { if b < 0 { r - b } else { r + b } } else { r }".into()),
        "rem_euclid" => made(two, same, "a % b".into()),
        "div_euclid" if signed => made(two, same, "let q = a / b\nif a % b < 0 { if b > 0 { q - 1 } else { q + 1 } } else { q }".into()),
        "div_euclid" => made(two, same, "a / b".into()),
        "signum" => made(one, same, "if a > 0 { 1 } else if a == 0 { 0 } else { -1 }".into()),
        "abs" | "wrapping_abs" => made(one, same, "if a < 0 { -a } else { a }".into()),
        "unsigned_abs" => made(one, u.clone(), format!("if a < 0 {{ (-a).to_{u}() }} else {{ a.to_{u}() }}")),
        "checked_abs" => made(one, option, format!("if a == {min} {{ .None }} else if a < 0 {{ .Some(-a) }} else {{ .Some(a) }}")),
        "to_le_bytes" | "to_ne_bytes" => made(one, format!("[u8; {bytes}]"), array(false)),
        "to_be_bytes" => made(one, format!("[u8; {bytes}]"), array(true)),
        "from_le_bytes" | "from_ne_bytes" => made(format!("b: [u8; {bytes}]"), same, join(false)),
        "from_be_bytes" => made(format!("b: [u8; {bytes}]"), same, join(true)),
        "checked_add_signed" => {
            let i = format!("i{bits}");
            made(format!("a: {t}, b: {i}"), option, format!("let s = a + b.to_{t}()\nif (b < 0) != (s < a) {{ .None }} else {{ .Some(s) }}"))
        }
        "saturating_add_signed" => {
            let i = format!("i{bits}");
            made(format!("a: {t}, b: {i}"), same, format!("let s = a + b.to_{t}()\nif (b < 0) == (s < a) {{ s }} else if b < 0 {{ 0 }} else {{ {max} }}"))
        }
        "midpoint" if !signed => made(two, same, "(a & b) + ((a ^ b) >> 1)".into()),
        "count" => made(two, "u64".into(), if signed { "if a > b { 0 } else { b.to_i64().to_u64() - a.to_i64().to_u64() + 1 }".into() } else { "if a > b { 0 } else { b.to_u64() - a.to_u64() + 1 }".into() }),
        "parse" => {
            let unsigned_text = if t == "u64" { "n".to_owned() } else { format!("n.to_{t}()") };
            let plain = if signed {
                format!("let limit: u64 = {}\nlet .Ok(parts) = rs.parse_digits(s, 10, limit, true) else {{ return .Err(rs.parse_error(s, 10, limit, true)) }}\nlet (minus, n) = parts\nif minus {{ .Ok((0 - n).to_{t}()) }} else {{ .Ok(n.to_{t}()) }}", (1u128 << (bits - 1)) - 1)
            } else {
                format!("let limit: u64 = {}\nlet .Ok(parts) = rs.parse_digits(s, 10, limit, false) else {{ return .Err(rs.parse_error(s, 10, limit, false)) }}\nlet n = parts.1\n.Ok({unsigned_text})", (1u128 << bits) - 1)
            };
            made("s: str".into(), format!("Result<{t}, rs.ParseIntError>"), plain)
        }
        "from_str_radix" => {
            let limit = if signed { (1u128 << (bits - 1)) - 1 } else { (1u128 << bits) - 1 };
            let give = if signed { format!("if parts.0 {{ .Ok((0 - parts.1).to_{t}()) }} else {{ .Ok(parts.1.to_{t}()) }}") } else if t == "u64" { ".Ok(parts.1)".to_owned() } else { format!(".Ok(parts.1.to_{t}())") };
            made(
                "s: str, radix: u32".into(),
                format!("Result<{t}, rs.ParseIntError>"),
                format!("let limit: u64 = {limit}\nlet .Ok(parts) = rs.parse_digits(s, radix.to_u64(), limit, {signed}) else {{ return .Err(rs.parse_error(s, radix.to_u64(), limit, {signed})) }}\n{give}"),
            )
        }
        _ => None,
    }
}

/// Bounds of an integer type.
fn range(t: &str) -> (i128, i128) {
    let bits = width(t);
    if t.starts_with('i') { (-(1i128 << (bits - 1)), (1i128 << (bits - 1)) - 1) } else { (0, (1i128 << bits) - 1) }
}

/// The body of `u8::try_from(x: u32)` and the like.
fn try_from(from: &str, to: &str) -> String {
    let ((low, high), (least, most)) = (range(from), range(to));
    let mut tests = Vec::new();
    if low < least {
        tests.push(format!("x < {least}"));
    }
    if high > most {
        tests.push(format!("x > {most}"));
    }
    let value = if from == to { "x".to_owned() } else { format!("x.to_{to}()") };
    if tests.is_empty() {
        format!(".Ok({value})")
    } else {
        let below = if low < least { format!("x < {least}") } else { "false".into() };
        let error = format!(".Err(rs.TryFromIntError {{ below: {below} }})");
        format!("if {} {{ {error} }} else {{ .Ok({value}) }}", tests.join(" || "))
    }
}

impl<'tcx> Cx<'_, 'tcx> {
    fn plain_helper(&mut self, name: String, params: String, result: String, body: String) -> R<String> {
        self.tr.helper(name.clone(), name, |_, name| {
            Ok(FnOut {
                name: name.to_owned(),
                head: format!("@overflow(wrap)\n@inline\npub fn {name}({params})"),
                result: format!(" -> {result}"),
                body: format!("{{\n{body}\n}}"),
                calls: BTreeSet::new(),
                needs: BTreeSet::new(),
            })
        })
    }

    /// The function for an integer method, if there is a template for it.
    pub fn int_method(&mut self, method: &str, t: &str) -> R<Option<String>> {
        let Some((params, result, body)) = template(method, t) else { return Ok(None) };
        self.plain_helper(format!("{t}_{method}"), params, result, body).map(Some)
    }

    pub fn int_try_from(&mut self, from: &str, to: &str) -> R<String> {
        self.plain_helper(
            format!("{to}_try_from_{from}"),
            format!("x: {from}"),
            format!("Result<{to}, rs.TryFromIntError>"),
            try_from(from, to),
        )
    }
}

//! A dependency can move the *definition* of a direct C import between
//! locked releases while continuing to re-export the identical symbol.
//! Check the named foreign declarations first. Only the callee position
//! in a direct MIR call terminator can then differ. Do not replace text.
use anyhow::{Context, Result, ensure};
use std::collections::{BTreeMap, BTreeSet};

type Paths = BTreeMap<String, String>;

fn split<'a>(provider: &str, rows: &'a str) -> Result<(Paths, BTreeSet<&'a str>)> {
    let mut functions = Paths::new();
    let mut other = BTreeSet::new();
    for row in rows.lines() {
        let fields = row.split('\t').collect::<Vec<_>>();
        let (kind, module, name, sig) = match fields.as_slice() {
            [kind @ "function", module, name, sig @ ..] if sig.len() == 2 => (kind, module, name, sig),
            [kind @ "variadic", module, name, sig @ ..] if sig.len() == 3 => (kind, module, name, sig),
            _ => {
                ensure!(other.insert(row), "duplicate provider evidence");
                continue;
            }
        };
        // Function identity, fixed arguments, promoted tail (if any)
        // and return type are exact. Only the module path can move.
        let key = format!("{kind}\t{name}\t{}", sig.join("\t"));
        let full =
            if module.is_empty() { format!("{provider}::{name}") } else { format!("{provider}::{module}::{name}") };
        ensure!(functions.insert(key, full).is_none(), "ambiguous provider declaration");
    }
    Ok((functions, other))
}

pub(super) fn paths(provider: &str, before: &str, after: &str) -> Result<Paths> {
    let (a, extra) = split(provider, before)?;
    let (b, other) = split(provider, after)?;
    ensure!(extra == other && a.keys().eq(b.keys()), "resolved declarations changed in locked tests");
    let mut moved = Paths::new();
    for (key, from) in a {
        let to = &b[&key];
        if from != *to {
            ensure!(moved.insert(from, to.clone()).is_none(), "ambiguous call relocation");
        }
    }
    Ok(moved)
}

fn direct(line: &str) -> Option<(&str, &str, &str)> {
    let (dest, expr) = line.strip_prefix("        _")?.split_once(" = ")?;
    let (callee, rest) = expr.split_once('(')?;
    if dest.is_empty()
        || !dest.bytes().all(|b| b.is_ascii_digit())
        || !rest.contains(") -> [return: bb")
        || !rest.ends_with("];\n")
    {
        return None;
    }
    Some((dest, callee, rest))
}

pub(super) fn check(before: &str, after: &str, allowed: &Paths) -> Result<()> {
    let mut used = BTreeSet::new();
    let mut target = after.split_inclusive('\n');
    for old in before.split_inclusive('\n') {
        let new = target.next().context("missing MIR line")?;
        if old == new {
            ensure!(!direct(old).is_some_and(|(_, callee, _)| allowed.contains_key(callee)), "incomplete relocation");
            continue;
        }
        let (dest, callee, rest) = direct(old).context("change outside a direct C call")?;
        let to = allowed.get(callee).context("unmatched foreign callee")?;
        ensure!(direct(new) == Some((dest, to.as_str(), rest)), "changed C call operands or control flow");
        used.insert(callee);
    }
    ensure!(target.next().is_none() && allowed.keys().map(String::as_str).eq(used), "unmatched call path changes");
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn only_the_checked_foreign_callee_can_move() -> Result<()> {
        let input = "variadic\ta\tmove_pages\tusize,i32\t*mut u8\ti32\nconstant\ta\tF\ti32\t4\ncomplete\tsys\n";
        let other = input.replace("a\tmove_pages", "b::inner\tmove_pages");
        let allowed = paths("sys", input, &other)?;
        let before =
            "        _4 = sys::a::move_pages(move _2, copy _3, move _1) -> [return: bb3, unwind unreachable];\n";
        let after = before.replace("::a::", "::b::inner::");
        check(before, &after, &allowed)?;
        assert!(check(&before.repeat(2), &format!("{after}{before}"), &allowed).is_err());
        for bad in [
            before.to_owned(),
            after.replace("bb3", "bb4"),
            after.replace("move _2", "move _1"),
            after.replace("_4 =", "_5 ="),
            after.replace("copy", "move"),
            after.replace("::b::", "::c::"),
            after.replace("unreachable", "continue"),
            after.replace("move _2", "move _2, move _2"),
            format!("{after}\n"),
        ] {
            assert!(check(before, &bad, &allowed).is_err(), "{bad}");
        }
        let literal = |text: &str| format!("        _2 = const {text:?};\n");
        assert!(check(&literal(before), &literal(&after), &allowed).is_err());
        for bad in [
            other.replace("move_pages", "moved"),
            other.replace("usize", "isize"),
            other.replace("*mut", "*const"),
            other.replace("4\n", "5\n"),
            other.replace("i32\n", "u32\n"),
            other.replace("variadic", "function"),
        ] {
            assert!(paths("sys", input, &bad).is_err(), "{bad}");
        }
        Ok(())
    }
}

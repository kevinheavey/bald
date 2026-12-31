//! Rust changes the function-pointer conversion kind and may renumber
//! allocations. Check the expected conversion sites separately.
use super::*;
use crate::mir_labels::{Labels, local};

fn cast(line: &str) -> Option<(&str, &str)> {
    let stmt = line.strip_suffix(" (FnPtrToPtr);")?;
    let (place, right) = stmt.trim_start().split_once(" = ")?;
    let (operand, ty) = right.split_once(" as ")?;
    let operand = operand.strip_prefix("move ").or_else(|| operand.strip_prefix("copy "))?;
    (local(place) && local(operand) && (ty.starts_with("*mut ") || ty.starts_with("*const "))).then_some((stmt, ty))
}

// Anonymous impl headers contain parentheses inside DefPathHash.
// The hash plus the remaining path names the method and its local items.
fn function(header: &str) -> Option<&str> {
    let text = header.strip_prefix("fn ")?;
    if let Some((prefix, tail)) = text.split_once(" DefPathHash(")
        && prefix.contains("<impl at ")
        && !prefix.contains('(')
        && let Some((_, method)) = tail.split_once(">::")
        && let Some((_, inputs)) = method.split_once('(')
    {
        return text.get(prefix.len() + 1..text.len() - inputs.len() - 1);
    }
    text.split_once('(').map(|(name, _)| name)
}
pub(super) fn compare<'a>(
    old: &'a str,
    new: &'a str,
    mut expected: BTreeMap<(&'a str, &'a str), usize>,
) -> Result<usize> {
    ensure!(old.ends_with('\n') == new.ends_with('\n'), "truncated pointer conversion MIR");
    let mut current = "";
    let mut labels = Labels::default();
    let mut rows = new.split_terminator('\n');
    for (index, prior) in old.split_terminator('\n').enumerate() {
        let next = rows.next().context("truncated pointer conversion MIR")?;
        if let Some(name) = function(prior).or_else(|| {
            prior
                .strip_prefix("static ")
                .or_else(|| prior.strip_prefix("const "))
                .and_then(|s| s.split_once(": "))
                .map(|(name, _)| name)
        }) {
            current = name;
        } else if prior == "}" {
            current = "";
        }
        if labels.row(index, prior, next)? {
            continue;
        }
        if let Some((stmt, ty)) = cast(prior)
            && (matches!(ty, "*mut ()" | "*const ()") || expected.contains_key(&(current, ty)))
        {
            let count = expected.get_mut(&(current, ty)).context("unexpected function-to-pointer conversion")?;
            ensure!(
                *count > 0 && next.strip_suffix(" (Transmute);") == Some(stmt),
                "different function conversion in {current}"
            );
            *count -= 1;
            continue;
        }
        ensure!(prior == next, "changed MIR at line {} in {current}", index + 1);
    }
    ensure!(rows.next().is_none() && expected.values().all(|n| *n == 0), "missing or extra function conversion");
    labels.finish()
}

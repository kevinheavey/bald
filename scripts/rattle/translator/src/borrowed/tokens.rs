//! Rust expands a type fragment once for each use of a macro capture.
//! Compare the complete expansions, admitting only the recorded fragment
//! pairs and their exact occurrence counts. Keep groups and literals.
use super::{Result, ensure, syntax::Edit};
use crate::expansion::tokens;
use std::collections::BTreeMap;

fn fragment(a: &[String], b: &[String], old: &[String], new: &[String]) -> Option<(usize, usize)> {
    if a.starts_with(old) && b.starts_with(new) {
        return Some((old.len(), new.len()));
    }
    // A derive can put the captured reference in a generic argument.
    // In Check<&'a T>, '<' touches '&'. In Check<T<'a>>, the two '>'
    // touch instead. Match both delimiters as part of the substitution,
    // retaining all punctuation and spacing elsewhere in the expansion.
    let (close, path) = new.split_last()?;
    let ends = |s: &[String], n: usize| s.get(n).is_some_and(|t| t == ">");
    if matches!(old.first().map(String::as_str), Some("&" | "joint:&"))
        && close == ">"
        && a.first()? == "joint:<"
        && b.first()? == "<"
        && a[1..].starts_with(old)
        && ends(a, old.len() + 1)
        && b[1..].starts_with(path)
        && b.get(new.len())? == "joint:>"
        && ends(b, new.len() + 1)
    {
        return Some((old.len() + 2, new.len() + 2));
    }
    None
}

pub(super) fn compare(old: &str, new: &str, edits: &[&Edit]) -> Result<()> {
    let mut changes = BTreeMap::new();
    for edit in edits {
        let pair = (tokens(&edit.old)?, tokens(&edit.new)?);
        ensure!(!pair.0.is_empty() && !pair.1.is_empty(), "empty wrapper fragment");
        *changes.entry(pair).or_insert(0usize) += edit.copies;
    }
    let a = tokens(old)?;
    let b = tokens(new)?;
    let (mut a, mut b) = (a.as_slice(), b.as_slice());
    while let (Some(x), Some(y)) = (a.first(), b.first()) {
        if x == y {
            a = &a[1..];
            b = &b[1..];
            continue;
        }
        let mut pairs = changes.iter_mut().filter_map(|((p, q), n)| {
            if *n == 0 {
                return None;
            }
            Some((fragment(a, b, p, q)?, n))
        });
        let Some(((p, q), n)) = pairs.next() else {
            anyhow::bail!("macro expansion changed beyond the wrapper reference ({x} to {y})");
        };
        ensure!(pairs.next().is_none(), "ambiguous wrapper fragments");
        *n -= 1;
        a = &a[p..];
        b = &b[q..];
    }
    ensure!(
        a.is_empty() && b.is_empty() && changes.values().all(|&n| n == 0),
        "missing or repeated wrapper reference in expansion"
    );
    Ok(())
}

#[test]
fn sole_generic_argument_preserves_the_enclosing_delimiters() -> Result<()> {
    let edit = Edit { path: "input.rs".into(), start: 0, old: "&'a Item".into(), new: "Item<'a>".into(), copies: 2 };
    let old = "struct A<'a>(&'a Item); fn check(){let _: Test<&'a Item>; use_it(x && y);}";
    let new = old.replace(&edit.old, &edit.new);
    compare(old, &new, &[&edit])?;
    for changed in [
        new.replace("Test<", "Test<<"),
        new.replace("Test<", "Other<"),
        new.replace(">>;", ">;"),
        new.replace(">>;", ">>=0;"),
        new.replace(">>;", ">,usize>;"),
        new.replace("&&", "& &"),
        new.replace("Item<'a>>", "Item<'b>>"),
        new.replace("Test<Item<'a>>", "Test<&'a Item>"),
    ] {
        assert!(compare(old, &changed, &[&edit]).is_err(), "{changed}");
    }
    Ok(())
}

#[test]
fn expansions_keep_expression_tokens_and_capture_counts() -> Result<()> {
    let edit = Edit { path: "input.rs".into(), start: 0, old: "&Record".into(), new: "Record<'_>".into(), copies: 2 };
    let old = r#"fn f(x: &Record, y: &Record) { ("token", a && b) }"#;
    let new = old.replace(&edit.old, &edit.new);
    compare(old, &new, &[&edit])?;
    for changed in [
        new.replace("token", "tokens"),
        new.replace("&&", "& &"),
        new.replacen(&edit.new, &edit.old, 1),
        new.replace("y:", "y: Record<'_>, z:"),
        new.replace("(\"token\", a && b)", "[\"token\", a && b]"),
        format!("{new} fn extra() {{}}"),
    ] {
        assert!(compare(old, &changed, &[&edit]).is_err(), "{changed}");
    }
    Ok(())
}

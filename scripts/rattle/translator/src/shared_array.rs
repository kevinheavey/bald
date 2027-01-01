//! Rattle has separate types for shared arrays and shared slices. For a
//! *new* allocation only, spell Rust's unsizing step using the standard
//! From<[T; N]> impl. Keep the argument, including its evaluation order,
//! and recheck the inferred array type and selected impl in both modes.
use crate::{graph::Package, resolve::Resolver, storage::at, test_scope::TestScope};
use anyhow::{Context, Result, bail, ensure};
use serde_json::{Value, json};
use std::{
    collections::BTreeMap,
    fs,
    path::{Path, PathBuf},
};

#[cfg(test)]
mod tests;

const RULE: &str = "fresh shared arrays to slices";

type Sites = BTreeMap<PathBuf, BTreeMap<usize, Site>>;

#[derive(Debug, PartialEq, Eq)]
struct Site {
    end: usize,
    handle: String,
    array: String,
}

pub(super) fn candidate(rows: &str) -> bool {
    rows.lines().any(|r| r.starts_with("shared_array\tnew\t"))
}

fn sites(src: &Path, rows: &str, op: &str) -> Result<Sites> {
    let mut found = Sites::new();
    for row in rows.lines().filter_map(|r| r.strip_prefix("shared_array\t")) {
        let fields = row.split('\t').collect::<Vec<_>>();
        let [state, lo, hi, handle, array] = fields.as_slice() else { bail!("invalid shared array record") };
        ensure!(matches!(*state, "new" | "from") && matches!(*handle, "Arc" | "Rc"), "unknown shared array");
        if *state != op {
            continue;
        }
        let (file, start) = at(src, lo)?;
        let (other, end) = at(src, hi)?;
        ensure!(file == other && start < end, "bad shared array location");
        let site = Site { end, handle: handle.to_string(), array: array.to_string() };
        ensure!(found.entry(file).or_default().insert(start, site).is_none(), "ambiguous shared array site");
    }
    Ok(found)
}

fn replacement(path: &str) -> Result<String> {
    // Preserve aliases and imports, skip arbitrary type syntax and
    // explicit arguments whose removal could change type inference.
    let f: syn::ExprPath = syn::parse_str(path)?;
    let parts = &f.path.segments;
    ensure!(
        f.qself.is_none()
            && f.attrs.is_empty()
            && parts.len() >= 2
            && parts.last().is_some_and(|p| p.ident == "new")
            && parts.iter().all(|p| p.arguments.is_empty())
            && !path.contains(['\n', '\r', '/']),
        "expected a simple shared array constructor"
    );
    let prefix = &path[..parts[parts.len() - 2].ident.span().byte_range().end];
    Ok(format!("<{prefix}<[_]> as ::std::convert::From<_>>::from"))
}

fn rewrite(src: &Path, edits: Sites) -> Result<(Sites, Vec<Value>)> {
    let mut expected = Sites::new();
    let mut report = vec![];
    for (file, spans) in edits {
        let input = fs::read_to_string(&file)?;
        let mut text = String::new();
        let mut cursor = 0;
        for (start, site) in spans {
            text.push_str(input.get(cursor..start).context("overlapping shared array edits")?);
            let path = input.get(start..site.end).context("invalid shared array callee")?;
            let to = replacement(path)?;
            let offset = text.len();
            text.push_str(&to);
            cursor = site.end;
            report.push(json!({"file":file.strip_prefix(src)?, "byte":start, "before":path, "after":to,
                "handle":site.handle, "array":site.array}));
            expected.entry(file.clone()).or_default().insert(offset, Site { end: text.len(), ..site });
        }
        text.push_str(&input[cursor..]);
        syn::parse_file(&text)?;
        fs::write(file, text)?;
    }
    Ok((expected, report))
}

fn check(src: &Path, expected: &Sites, after: &str) -> Result<()> {
    ensure!(!candidate(after), "remaining shared array coercion");
    let actual = sites(src, after, "from")?;
    for (file, spans) in expected {
        for (start, site) in spans {
            ensure!(
                actual.get(file).and_then(|observed| observed.get(start)) == Some(site),
                "shared array conversion changed inferred type or selected a different implementation"
            );
        }
    }
    Ok(())
}

pub(super) fn apply(src: &Path, id: &str, p: &Package, r: &Resolver<'_>, rows: &str) -> Result<Value> {
    let edits = sites(src, rows, "new")?;
    let (other, _) = TestScope::inspect(id, p, r, || r.discover_mode(id, p, src, !p.test))?;
    let other = other.context("shared arrays require both Rust configurations")?;
    ensure!(!edits.is_empty() && edits == sites(src, &other, "new")?, "shared arrays vary under cfg(test)");
    let before = [r.location_inputs(id, p, src, false)?, r.location_inputs(id, p, src, true)?];
    let (expected, report) = rewrite(src, edits)?;
    let mut after = vec![];
    for test in [false, true] {
        r.check_lints(id, p, src, test)?;
        check(src, &expected, &r.discover_mode(id, p, src, test)?)?;
        after.push(r.location_inputs(id, p, src, test)?);
    }
    let (tracked, unread) = crate::script::check_read_locations(&p.src, src, &before, &after)?;
    Ok(json!({"rule":RULE, "classification":"compatibility", "requires_review":true,
        "sites":report, "tracked_references":tracked, "unread_sources":unread,
        "limit":"Only a fresh Global Arc or Rc with an implicit array-to-slice coercion. The standard shared slice representation and its allocator behavior are target-specific."}))
}

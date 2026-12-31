//! Preserve Rust's evaluation order. Both operands must be borrowed before
//! either lock is read. Leave !=, references and other operators alone.
use crate::{graph::Package, reports::digest_bytes, resolve::Resolver, storage::at, test_scope::TestScope};
use anyhow::{Context, Result, bail, ensure};
use serde_json::{Value, json};
use std::{
    collections::BTreeMap,
    fs,
    path::{Path, PathBuf},
};
use syn::spanned::Spanned;

#[cfg(test)]
mod tests;

const HELPER: &str = r#"
#[inline(always)]
fn __bald_once_eq<T: ::core::cmp::PartialEq>(a: &::std::sync::OnceLock<T>, b: &::std::sync::OnceLock<T>) -> bool {
    a.get() == b.get()
}
"#;

type Edits = BTreeMap<PathBuf, BTreeMap<usize, (usize, String)>>;
type Expected = BTreeMap<(PathBuf, usize), String>;
fn plan(src: &Path, rows: &str) -> Result<Edits> {
    let mut out = Edits::new();
    for line in rows.lines().filter_map(|r| r.strip_prefix("once_comparison\t")) {
        let fields = line.split('\t').collect::<Vec<_>>();
        let [a, b, elem] = fields.as_slice() else { bail!("invalid OnceLock equality record") };
        let (file, lo) = at(src, a)?;
        let (same, hi) = at(src, b)?;
        ensure!(file == same && lo < hi, "invalid OnceLock span");
        ensure!(out.entry(file).or_default().insert(lo, (hi, elem.to_string())).is_none(), "ambiguous OnceLock site");
    }
    Ok(out)
}

fn expression(s: &str) -> Result<String> {
    let mut expr = syn::parse_str::<syn::Expr>(s)?;
    while let syn::Expr::Paren(p) = expr {
        ensure!(p.attrs.is_empty(), "attributes on OnceLock equality");
        expr = *p.expr;
    }
    let syn::Expr::Binary(b) = expr else { bail!("unexpected OnceLock comparison") };
    ensure!(b.attrs.is_empty() && matches!(b.op, syn::BinOp::Eq(_)), "unsupported OnceLock operator");
    let operand = |x: &syn::Expr| s.get(x.span().byte_range()).context("invalid OnceLock operand");
    let (a, b) = (operand(&b.left)?, operand(&b.right)?);
    Ok(format!("crate::__bald_once_eq(&({a}), &({b}))"))
}

fn edit(src: &Path, edits: Edits) -> Result<(Expected, Vec<Value>)> {
    let mut files = vec![];
    crate::specialize::files(src, &mut files)?;
    for file in files {
        ensure!(!fs::read_to_string(file)?.contains("__bald_once_eq"), "OnceLock helper name collision");
    }
    let mut expected = Expected::new();
    let mut sites = vec![];
    for (path, items) in edits {
        let old = fs::read_to_string(&path)?;
        let mut new = String::new();
        let mut from = 0;
        for (lo, (hi, elem)) in items {
            new.push_str(old.get(from..lo).context("overlapping OnceLock comparisons")?);
            let text = old.get(lo..hi).context("invalid OnceLock coordinates")?;
            let replacement = expression(text)?;
            sites.push(
                json!({"file":path.strip_prefix(src)?,"byte":lo,"element":elem,"before":text,"after":replacement}),
            );
            expected.insert((path.clone(), new.len()), elem);
            new.push_str(&replacement);
            from = hi;
        }
        new.push_str(&old[from..]);
        fs::write(&path, new)?;
    }
    let path = src.join("lib.rs");
    fs::write(&path, fs::read_to_string(&path)? + HELPER)?;
    Ok((expected, sites))
}

fn verify(src: &Path, expected: &Expected, facts: &str, mir: &str) -> Result<String> {
    let mut observed = Expected::new();
    for line in facts.lines() {
        ensure!(!line.starts_with("once_comparison\t"), "untranslated OnceLock comparison");
        if let Some(site) = line.strip_prefix("once_result\t") {
            let (loc, elem) = site.split_once('\t').context("missing OnceLock element")?;
            ensure!(observed.insert(at(src, loc)?, elem.to_owned()).is_none(), "duplicate OnceLock call");
        }
    }
    ensure!(observed == *expected, "OnceLock type or callee changed");
    let code = mir
        .strip_suffix("once-mir-complete\n")
        .context("OnceLock helper differs from the standard PartialEq implementation")?;
    ensure!(!code.is_empty() && code.lines().all(|s| s.starts_with("mir\t")), "invalid optimized OnceLock evidence");
    Ok(digest_bytes(code.as_bytes()))
}

pub fn apply(src: &Path, id: &str, p: &Package, r: &Resolver<'_>, facts: &str) -> Result<Value> {
    let items = plan(src, facts)?;
    let (other, _) = TestScope::inspect(id, p, r, || r.discover_mode(id, p, src, !p.test))?;
    ensure!(
        !items.is_empty() && items == plan(src, &other.context("OnceLock requires both configurations")?)?,
        "OnceLock equality changes under cfg(test)"
    );
    let lib = r.forward(id, p, src, false)?;
    let tests = r.forward(id, p, src, true)?;
    let (expected, sites) = edit(src, items)?;
    let mut after = vec![];
    let mut hashes = vec![];
    for test in [false, true] {
        r.check_lints(id, p, src, test)?;
        hashes.push(verify(src, &expected, &r.discover_mode(id, p, src, test)?, &r.once_eq(id, p, src, test)?)?);
        after.push(r.forward(id, p, src, test)?);
    }
    let tracked = crate::script::check_forward_locations(&p.src, src, &lib, Some(&tests), &after)?;
    Ok(json!({"rule":"OnceLock equality","classification":"experimental","sites":sites,
        "tracked_references":tracked,"helper_sha256":digest_bytes(HELPER.as_bytes()),"rust_mir_sha256":hashes,
        "verification":"optimized generic Rust MIR compared with the sysroot impl, library and test",
        "limit":"Direct == on two standard OnceLock values. Uses the Rattle library's own publication and access operations."}))
}

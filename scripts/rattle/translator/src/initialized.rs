//! Keep the data pointer and element count of a shared slice while
//! changing MaybeUninit<T> to T. The existing unsafe site is responsible
//! for validity of every element. No element is read by the helper.
use crate::{
    graph::Package, import_cleanup::Inventory, reports::digest_bytes, resolve::Resolver, storage::at,
    test_scope::TestScope,
};
use anyhow::{Context, Result, bail, ensure};
use serde_json::{Value, json};
use std::{
    collections::BTreeMap,
    fs,
    ops::Range,
    path::{Path, PathBuf},
};
use syn::{spanned::Spanned, visit::Visit};

pub mod methods;
#[cfg(test)]
mod tests;
pub mod views;
pub mod write;

const HELPER: &str = r#"
#[inline(always)]
unsafe fn __iv<T>(s: &[::core::mem::MaybeUninit<T>]) -> &[T] {
    // SAFETY: the caller promises initialized elements. MaybeUninit
    // preserves layout, and the source fixes the extent and lifetime.
    unsafe { ::core::slice::from_raw_parts(s.as_ptr().cast::<T>(), s.len()) }
}
"#;

#[derive(Debug, PartialEq, Eq)]
struct Site {
    end: usize,
    arg: Range<usize>,
    binding: usize,
    element: String,
}

type Plan = BTreeMap<PathBuf, BTreeMap<usize, Site>>;

fn plan(src: &Path, records: &str) -> Result<Plan> {
    let mut out = Plan::new();
    for row in records.lines().filter_map(|r| r.strip_prefix("initialized_slice\t")) {
        let fields = row.split('\t').collect::<Vec<_>>();
        let [lo, hi, a, b, local, element] = fields.as_slice() else { bail!("invalid initialized slice evidence") };
        let (path, start) = at(src, lo)?;
        let pos = |loc: &str| -> Result<usize> {
            let (file, offset) = at(src, loc)?;
            ensure!(file == path, "slice and binding are in different files");
            Ok(offset)
        };
        let site = Site { end: pos(hi)?, arg: pos(a)?..pos(b)?, binding: pos(local)?, element: element.to_string() };
        ensure!(
            site.binding < start && start < site.arg.start && site.arg.start < site.arg.end && site.arg.end < site.end,
            "invalid initialized slice locations"
        );
        ensure!(out.entry(path).or_default().insert(start, site).is_none(), "ambiguous initialized slice");
    }
    Ok(out)
}

// Rustc can retain unexpanded spans for arguments inside a macro. Require
// a source-level borrow outside token streams before replacing the casts.
#[derive(Default)]
struct Borrows(BTreeMap<usize, usize>);
impl<'a> Visit<'a> for Borrows {
    fn visit_expr_reference(&mut self, e: &'a syn::ExprReference) {
        if e.attrs.is_empty() && e.mutability.is_none() {
            let span = e.span().byte_range();
            self.0.insert(span.start, span.end);
        }
        syn::visit::visit_expr_reference(self, e);
    }
}

fn check(src: &Path, planned: &Plan, records: &str) -> Result<()> {
    let checked = records.lines().filter_map(|s| s.strip_prefix("initialized_helper\t")).collect::<Vec<_>>();
    let root = src.join("lib.rs");
    let code = fs::read_to_string(&root)?;
    let base = code.strip_suffix(HELPER).context("changed initialized slice helper")?.len();
    let constructor = HELPER.find("::core::slice::from_raw_parts").context("missing slice constructor")?;
    ensure!(
        checked.len() == 1 && at(src, checked[0])? == (root, base + constructor),
        "unresolved initialized slice helper"
    );
    let mut missing = planned
        .iter()
        .flat_map(|(file, edits)| edits.iter().map(|(lo, site)| ((file.clone(), *lo), site)))
        .collect::<BTreeMap<_, _>>();
    for row in records.lines() {
        ensure!(!row.starts_with("initialized_slice\t"), "unresolved initialized slice");
        if let Some(row) = row.strip_prefix("initialized_result\t") {
            let fields = row.split('\t').collect::<Vec<_>>();
            let [start, binding, element] = fields.as_slice() else { bail!("invalid initialized slice result") };
            let key = at(src, start)?;
            let site = missing.remove(&key).context("unexpected initialized slice")?;
            ensure!(
                site.element == *element && at(src, binding)? == (key.0, site.binding),
                "initialized slice type or binding changed"
            );
        }
    }
    ensure!(missing.is_empty(), "missing initialized slice result");
    Ok(())
}

pub fn apply(src: &Path, id: &str, p: &Package, r: &Resolver<'_>, rows: &str) -> Result<Value> {
    let edits = plan(src, rows)?;
    let (other, _) = TestScope::inspect(id, p, r, || r.discover_mode(id, p, src, !p.test))?;
    let other = other.context("initialized slice requires library and test inputs")?;
    ensure!(!edits.is_empty() && edits == plan(src, &other)?, "initialized slice differs under cfg(test)");
    let mut files = vec![];
    crate::specialize::files(src, &mut files)?;
    for file in files {
        ensure!(!fs::read_to_string(file)?.contains("__iv"), "initialized slice helper name collision");
    }
    let lib = r.forward(id, p, src, false)?;
    let tests = r.forward(id, p, src, true)?;
    let imports = Inventory::capture(edits.keys().cloned().collect(), id, p, src, r)?;
    let mut changes = vec![];
    for (path, sites) in &edits {
        let mut code = fs::read_to_string(path)?;
        let mut borrows = Borrows::default();
        borrows.visit_file(&syn::parse_file(&code)?);
        let mut limit = code.len();
        for (&lo, site) in sites.iter().rev() {
            ensure!(
                site.end <= limit && borrows.0.get(&lo) == Some(&site.end),
                "initialized slice requires a direct borrow outside macros"
            );
            let before = code.get(lo..site.end).context("invalid slice borrow")?;
            let arg = code.get(site.arg.clone()).context("invalid slice argument")?;
            let _: syn::Ident = syn::parse_str(arg)?;
            let call = format!("crate::__iv({arg})");
            let width = before.len();
            ensure!(
                call.len() <= width
                    && before.is_ascii()
                    && !before.contains(['\n', '\r', '\t', '!', '#'])
                    && !before.contains("/*"),
                "cannot preserve initialized slice coordinates"
            );
            changes.push(json!({"file":path.strip_prefix(src)?,"byte":lo,"before":before,"after":call,
                "binding":site.binding,"element":site.element}));
            code.replace_range(lo..site.end, &format!("{call:width$}"));
            limit = lo;
        }
        fs::write(path, code)?;
    }
    let root = src.join("lib.rs");
    fs::write(&root, fs::read_to_string(&root)? + HELPER)?;
    let removed = imports.clean(id, p, src, r)?;
    let mut after = vec![];
    for test in [false, true] {
        r.check_lints(id, p, src, test)?;
        check(src, &edits, &r.discover_mode(id, p, src, test)?)?;
        after.push(r.forward(id, p, src, test)?);
    }
    let tracked = crate::script::check_forward_locations(&p.src, src, &lib, Some(&tests), &after)?;
    Ok(json!({"rule":"initialized slice view","classification":"experimental","fixed_width":true,"sites":changes,
        "tracked_references":tracked,"removed_imports":removed,"helper_sha256":digest_bytes(HELPER.as_bytes()),
        "limit":"A shared MaybeUninit slice becomes a shared slice of the same element type. The unsafe caller must have initialized every element of the selected slice."}))
}

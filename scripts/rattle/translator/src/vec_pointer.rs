//! Preserve access to the whole allocation in a direct Vec::as_mut_ptr
//! forwarder. In the Rust dialect the same name can call the trait itself.
use crate::{
    graph::Package, import_cleanup::Inventory, reports::digest_bytes, resolve::Resolver, storage::at,
    test_scope::TestScope,
};
use anyhow::{Context, Result, bail, ensure};
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    ops::Range,
    path::{Path, PathBuf},
};
use syn::{spanned::Spanned, visit::Visit};

#[cfg(test)]
mod tests;

const HELPER: &str = r#"
#[inline(always)]
fn __vp<T>(buf: &mut ::std::vec::Vec<T>) -> *mut T {
    // SAFETY: a global Vec transfers its allocation once. Restore it
    // immediately with exactly its original pointer, length and capacity.
    // No element or slice reference is created, even for spare capacity.
    unsafe {
        let (address, len, cap) = ::core::mem::take(buf).into_parts();
        *buf = ::std::vec::Vec::from_parts(address, len, cap);
        address.as_ptr()
    }
}
"#;

#[derive(Debug, PartialEq, Eq)]
struct Site {
    end: usize,
    arg: Range<usize>,
    parameter: usize,
    references: usize,
    item: String,
}

type Plan = BTreeMap<PathBuf, BTreeMap<usize, Site>>;

fn sites(src: &Path, rows: &str, tag: &str) -> Result<Plan> {
    let mut plan = Plan::new();
    for row in rows.lines().filter_map(|s| s.strip_prefix(tag)) {
        let parts = row.split('\t').collect::<Vec<_>>();
        let [lo, hi, arg, end, param, refs, ty] = parts.as_slice() else { bail!("invalid Vec pointer record") };
        let (file, start) = at(src, lo)?;
        let pos = |s: &str| -> Result<_> {
            let (path, offset) = at(src, s)?;
            ensure!(path == file, "vector pointer wrapper spans multiple files");
            Ok(offset)
        };
        let site = Site {
            end: pos(hi)?,
            arg: pos(arg)?..pos(end)?,
            parameter: pos(param)?,
            references: refs.parse()?,
            item: ty.to_string(),
        };
        ensure!(
            site.parameter < start
                && start <= site.arg.start
                && site.arg.start < site.arg.end
                && site.arg.end <= site.end
                && site.references != 0,
            "invalid vector pointer offsets"
        );
        ensure!(plan.entry(file).or_default().insert(start, site).is_none(), "ambiguous vector pointer call");
    }
    Ok(plan)
}

#[derive(Default)]
struct Direct(BTreeSet<(usize, usize)>);
impl<'a> Visit<'a> for Direct {
    fn visit_expr(&mut self, e: &'a syn::Expr) {
        let direct = match e {
            syn::Expr::MethodCall(m) => {
                m.method == "as_mut_ptr" && m.args.is_empty() && m.attrs.is_empty() && m.turbofish.is_none()
            }
            syn::Expr::Call(c) => {
                c.args.len() == 1
                    && c.attrs.is_empty()
                    && matches!(&*c.func,syn::Expr::Path(p) if
                p.path.segments.last().is_some_and(|s|s.ident=="as_mut_ptr"))
            }
            _ => false,
        };
        if direct {
            let span = e.span().byte_range();
            self.0.insert((span.start, span.end));
        }
        syn::visit::visit_expr(self, e);
    }
}

fn check(src: &Path, rows: &str, expected: &Plan) -> Result<()> {
    let mut calls = rows.lines().filter_map(|s| s.strip_prefix("vec_pointer_helper\t")).collect::<Vec<_>>();
    calls.sort_unstable();
    ensure!(calls == ["as_ptr", "from_parts", "into_parts", "take"], "unexpected vector pointer helper resolution");
    ensure!(sites(src, rows, "vec_pointer\t")?.is_empty(), "unresolved vector pointer forwarder");
    let mut after = sites(src, rows, "vec_pointer_after\t")?;
    for (file, edits) in expected {
        let text = fs::read_to_string(file)?;
        let mut replacements = after.remove(file).context("missing vector pointer file")?;
        for (lo, old) in edits {
            let new = replacements.remove(lo).context("missing vector pointer call")?;
            ensure!(
                new.references == old.references
                    && new.parameter == old.parameter
                    && new.item == old.item
                    && text.get(*lo..new.end) == Some(&format!("crate::__vp({})", &text[new.arg])),
                "vector pointer input, binding or element changed"
            );
        }
        ensure!(replacements.is_empty(), "extra generated vector pointer call");
    }
    ensure!(after.is_empty(), "extra generated vector pointer source");
    Ok(())
}

pub fn apply(src: &Path, id: &str, p: &Package, r: &Resolver<'_>, rows: &str) -> Result<Value> {
    let edits = sites(src, rows, "vec_pointer\t")?;
    let (other, _) = TestScope::inspect(id, p, r, || r.discover_mode(id, p, src, !p.test))?;
    ensure!(
        !edits.is_empty()
            && edits == sites(src, &other.context("vector pointers need both compiler modes")?, "vec_pointer\t")?,
        "vector pointer forwarders differ under cfg(test)"
    );
    let mut files = vec![];
    crate::specialize::files(src, &mut files)?;
    for f in files {
        ensure!(!fs::read_to_string(&f)?.contains("__vp"), "vector pointer helper collision");
    }
    let lib = r.forward(id, p, src, false)?;
    let tests = r.forward(id, p, src, true)?;
    let imports = Inventory::capture(edits.keys().cloned().collect(), id, p, src, r)?;
    let mut changes = vec![];
    for (path, sites) in &edits {
        let mut text = fs::read_to_string(path)?;
        let mut direct = Direct::default();
        direct.visit_file(&syn::parse_file(&text)?);
        for (&lo, site) in sites.iter().rev() {
            ensure!(direct.0.contains(&(lo, site.end)), "expected direct Vec pointer call outside macros");
            let arg = text.get(site.arg.clone()).context("invalid vector parameter span")?;
            let original = &text[lo..site.end];
            let call = format!("crate::__vp({arg})");
            let width = original.len();
            ensure!(
                original.is_ascii() && !original.contains(['\n', '\r', '\t', '#', '!', '/']) && call.len() <= width,
                "cannot preserve vector pointer coordinates"
            );
            changes.push(json!({"file":path.strip_prefix(src)?,"byte":lo,"before":original,"after":call,
             "parameter":site.parameter,"references":site.references,"element":site.item}));
            text.replace_range(lo..site.end, &format!("{call:width$}"));
        }
        fs::write(path, text)?;
    }
    let path = src.join("lib.rs");
    fs::write(&path, fs::read_to_string(&path)? + HELPER)?;
    let removed = imports.clean(id, p, src, r)?;
    let mut after = vec![];
    for test in [false, true] {
        r.check_lints(id, p, src, test)?;
        check(src, &r.discover_mode(id, p, src, test)?, &edits)?;
        after.push(r.forward(id, p, src, test)?);
    }
    let tracked = crate::script::check_forward_locations(&p.src, src, &lib, Some(&tests), &after)?;
    Ok(json!({"rule":"mutable vector pointer forwarding","classification":"experimental","fixed_width":true,
        "helper_sha256":digest_bytes(HELPER.as_bytes()),"tracked_references":tracked,"removed_imports":removed,"sites":changes,
        "limit":"Only direct forwarding through mutable references to Global vectors. The allocation transfer and raw pointer use need proof."}))
}

//! Keep conversions local to use sites. The newly imported trait has
//! one fresh method, so it cannot participate in any unedited call.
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

pub const NAME: &str = "rt_buf";
pub const MANIFEST: &str = "buffers.json";
pub const SOURCE: &str = include_str!("buffers/library.rs");
const TRAIT: &str = "\nuse ::rt_buf::ToArray as _;\n";

pub fn candidate(rows: &str) -> bool {
    rows.lines().any(|line| line.starts_with("buffer_array\t") || line.starts_with("buffer_cells\t"))
}

#[derive(Debug, PartialEq, Eq)]
enum Site {
    Array { elem: String, length: String },
    Cells { elem: String, local: usize, arg: Range<usize>, end: usize },
}
type Plan = BTreeMap<PathBuf, BTreeMap<usize, Site>>;

fn plan(src: &Path, rows: &str) -> Result<Plan> {
    let mut edits = Plan::new();
    for row in rows.lines().filter(|line| line.starts_with("buffer_")) {
        let fields = row.split('\t').collect::<Vec<_>>();
        let [kind, start, rest @ ..] = fields.as_slice() else { bail!("invalid conversion evidence") };
        let (path, lo) = at(src, start)?;
        let offset = |loc: &str| -> Result<_> {
            let (file, pos) = at(src, loc)?;
            ensure!(file == path, "conversion spans multiple source files");
            Ok(pos)
        };
        let site = match (*kind, rest) {
            ("buffer_array", [elem, n]) => Site::Array { elem: elem.to_string(), length: n.to_string() },
            ("buffer_cells", [binding, elem, a, b, hi]) => {
                let (local, arg, end) = (offset(binding)?, offset(a)?..offset(b)?, offset(hi)?);
                ensure!(local < lo && lo < arg.start && arg.start < arg.end && arg.end < end, "invalid cell borrow");
                Site::Cells { elem: elem.to_string(), local, arg, end }
            }
            _ => bail!("unknown or previously rewritten buffer operation"),
        };
        ensure!(edits.entry(path).or_default().insert(lo, site).is_none(), "ambiguous conversion");
    }
    Ok(edits)
}

fn verify(src: &Path, edits: &Plan, rows: &str) -> Result<()> {
    let mut missing = edits
        .iter()
        .flat_map(|(path, entries)| entries.iter().map(|(lo, site)| ((path.clone(), *lo), site)))
        .collect::<BTreeMap<_, _>>();
    for line in rows.lines().filter(|line| line.starts_with("buffer_")) {
        let fields = line.split('\t').collect::<Vec<_>>();
        let [kind, start, first, last] = fields.as_slice() else { bail!("unresolved buffer operation") };
        let key = at(src, start)?;
        match (missing.remove(&key).context("unexpected conversion")?, *kind) {
            (Site::Array { elem, length }, "buffer_array_result") if elem == first && length == last => {}
            (Site::Cells { elem, local, .. }, "buffer_cells_result")
                if elem == last && at(src, first)? == (key.0, *local) => {}
            _ => bail!("conversion binding or type changed"),
        }
    }
    ensure!(missing.is_empty(), "missing resolved conversions");
    Ok(())
}

#[derive(Default)]
struct Calls {
    arrays: BTreeSet<usize>,
    cells: BTreeMap<usize, (Range<usize>, usize)>,
}

impl<'a> Visit<'a> for Calls {
    fn visit_expr_method_call(&mut self, node: &'a syn::ExprMethodCall) {
        if node.attrs.is_empty() && node.args.is_empty() && node.turbofish.is_none() {
            if node.method == "try_into" {
                self.arrays.insert(node.method.span().byte_range().start);
            } else if node.method == "as_slice_of_cells"
                && let syn::Expr::Call(call) = node.receiver.as_ref()
                && call.attrs.is_empty()
                && call.args.len() == 1
                && let syn::Expr::Path(f) = call.func.as_ref()
                && f.attrs.is_empty()
                && f.qself.is_none()
                && f.path.segments.iter().all(|s| s.arguments.is_none())
                && let syn::Expr::Path(arg) = &call.args[0]
                && arg.attrs.is_empty()
                && arg.qself.is_none()
                && arg.path.get_ident().is_some()
            {
                let range = node.span().byte_range();
                self.cells.insert(range.start, (arg.span().byte_range(), range.end));
            }
        }
        syn::visit::visit_expr_method_call(self, node);
    }
}

fn rewrite(src: &Path, edits: &Plan, imports: &mut Inventory) -> Result<Vec<Value>> {
    let mut changes = Vec::new();
    for (path, file) in edits {
        let mut text = fs::read_to_string(path)?;
        let mut calls = Calls::default();
        calls.visit_file(&syn::parse_file(&text)?);
        let mut arrays = false;
        let mut limit = text.len();
        for (&lo, site) in file.iter().rev() {
            let (hi, new, detail) = match site {
                Site::Array { elem, length } => {
                    ensure!(
                        calls.arrays.contains(&lo) && text.get(lo..lo + 8) == Some("try_into"),
                        "indirect boxed conversion"
                    );
                    arrays = true;
                    (lo + 8, "__rt_arr".to_owned(), json!({"element":elem,"length":length}))
                }
                Site::Cells { elem, local, arg, end } => {
                    ensure!(calls.cells.get(&lo) == Some(&(arg.clone(), *end)), "indirect Cell conversion");
                    let value = text.get(arg.clone()).context("invalid Cell argument")?;
                    (*end, format!("::rt_buf::view({value})"), json!({"element":elem,"local":local}))
                }
            };
            let old = text.get(lo..hi).context("invalid conversion extent")?;
            let width = old.len();
            ensure!(
                hi <= limit
                    && new.len() <= width
                    && old.is_ascii()
                    && !old.contains(['\n', '\r', '\t', '!', '#'])
                    && !old.contains("/*"),
                "cannot preserve buffer conversion coordinates"
            );
            changes.push(json!({"file":path.strip_prefix(src)?,"byte":lo,"before":old,"after":new,"type":detail}));
            text.replace_range(lo..hi, &format!("{new:width$}"));
            limit = lo;
        }
        fs::write(path, text)?;
        if arrays {
            imports.append(path, TRAIT)?;
        }
    }
    Ok(changes)
}

pub fn apply(root: &Path, src: &Path, id: &str, p: &Package, r: &Resolver<'_>, rows: &str) -> Result<(String, Value)> {
    ensure!(p.edition != "2015", "slice conversions need the extern prelude");
    let edits = plan(src, rows)?;
    let (other, _) = TestScope::inspect(id, p, r, || r.discover_mode(id, p, src, !p.test))?;
    let other = other.context("slice conversions require library and test inputs")?;
    ensure!(!edits.is_empty() && edits == plan(src, &other)?, "slice conversions differ under cfg(test)");
    let mut files = vec![];
    crate::specialize::files(src, &mut files)?;
    for file in files {
        let text = fs::read_to_string(file)?;
        ensure!(
            !text.split(|c: char| c != '_' && !c.is_alphanumeric()).any(|s| s == NAME || s == "__rt_arr"),
            "slice conversion helper name collision"
        );
    }
    let lib = r.forward(id, p, src, false)?;
    let tests = r.forward(id, p, src, true)?;
    let mut imports = Inventory::capture(edits.keys().cloned().collect(), id, p, src, r)?;
    let sites = rewrite(src, &edits, &mut imports)?;
    let label = crate::support::publish(root, NAME, SOURCE)?;
    let manifest = src.parent().context("missing package")?.join(MANIFEST);
    let evidence = json!({"library":label,"implementation_sha256":digest_bytes(SOURCE.as_bytes())});
    crate::save_json(&manifest, &evidence)?;
    let removed = imports.clean(id, p, src, r)?;
    let mut after = Vec::new();
    for test in [false, true] {
        r.check_lints(id, p, src, test)?;
        verify(src, &edits, &r.discover_mode(id, p, src, test)?)?;
        after.push(r.forward(id, p, src, test)?);
    }
    let tracked = crate::script::check_forward_locations(&p.src, src, &lib, Some(&tests), &after)?;
    let report = json!({"rule":"slice conversions","classification":"experimental","fixed_width":true,
        "tracked_references":tracked,"sites":sites,"removed_imports":removed,"support":evidence,
        "limit":"Shares Cell layout with core and hands Global allocations directly to equal-length arrays. The support library uses unsafe operations and needs its own verdict."});
    Ok((label, report))
}

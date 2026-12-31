//! Sized representation of a non-owning slice pointer. For every Rust
//! metadata check the support type is an alias to the original NonNull<[T]>,
//! including across crate boundaries. The Rattle library carries both words.
use crate::{
    graph::Package, import_cleanup::Inventory, reports::digest_bytes, resolve::Resolver, storage::at,
    test_scope::TestScope,
};
use anyhow::{Context, Result, bail, ensure};
use serde_json::{Value, json};
use std::{
    cmp::Reverse,
    collections::BTreeMap,
    fs,
    ops::Range,
    path::{Path, PathBuf},
};
use syn::{spanned::Spanned, visit::Visit};
mod library;
#[cfg(test)]
mod tests;
pub const NAME: &str = "rt_slice_ptr";
pub const MANIFEST: &str = "slice-pointer.json";
pub const REFERENCE: &str = include_str!("slice_ptr/alias.rs");

pub fn candidate(rows: &str) -> bool {
    // Aliases imported from another library may leave no local type
    // spelling. A definite ABI or representation use still has to stop.
    rows.lines().any(|line| line.starts_with("slice_ptr_") && !line.starts_with("slice_ptr_maybe_"))
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct Site {
    range: Range<usize>,
    operation: String,
    detail: String,
}
type Plan = BTreeMap<PathBuf, Vec<Site>>;

fn ordered(plan: &mut Plan) -> Result<()> {
    for list in plan.values_mut() {
        list.sort_by_key(|s| (s.range.start, Reverse(s.range.end)));
        ensure!(list.windows(2).all(|w| w[0].range != w[1].range), "ambiguous slice pointer site");
    }
    Ok(())
}

fn plan(src: &Path, rows: &str, after: bool) -> Result<Plan> {
    let mut edits = Plan::new();
    let tag = if after { "slice_ptr_result" } else { "slice_ptr_edit" };
    for line in rows.lines().filter(|line| line.starts_with("slice_ptr_")) {
        let fields = line.split('\t').collect::<Vec<_>>();
        match fields.as_slice() {
            ["slice_ptr_block", why, at] => bail!("{why} at {at}"),
            ["slice_ptr_foreign" | "slice_ptr_maybe_foreign", name] => {
                bail!("cannot establish the slice pointer ABI of foreign signature or static {name}")
            }
            ["slice_ptr_bits" | "slice_ptr_maybe_bits", at] => {
                bail!("cannot establish the slice pointer bit representation at {at}")
            }
            [kind, operation @ ("type" | "raw" | "parts" | "data" | "shared" | "unique"), start, end, detail]
                if *kind == tag && !detail.is_empty() =>
            {
                let (file, lo) = at(src, start)?;
                let (other, hi) = at(src, end)?;
                ensure!(file == other && lo < hi, "invalid slice pointer span");
                edits.entry(file).or_default().push(Site {
                    range: lo..hi,
                    operation: operation.to_string(),
                    detail: detail.to_string(),
                });
            }
            _ => bail!("unmatched slice pointer evidence {line}"),
        }
    }
    ordered(&mut edits)?;
    Ok(edits)
}

// HIR may have the span of a macro argument that is also stringified.
// Match only direct source with no explicit type arguments on callees.
// The original arguments and slice element type remain verbatim.
#[derive(Default)]
struct Direct<'a> {
    types: BTreeMap<(usize, usize), &'a syn::TypeSlice>,
    calls: BTreeMap<(usize, usize), &'a syn::ExprCall>,
    receivers: BTreeMap<(usize, usize), &'a syn::Expr>,
}
fn key(range: &Range<usize>) -> (usize, usize) {
    (range.start, range.end)
}
fn plain(call: &syn::ExprCall) -> bool {
    call.attrs.is_empty()
        && matches!(call.func.as_ref(),syn::Expr::Path(p)
        if p.qself.is_none() && p.attrs.is_empty() && p.path.segments.iter().all(|s|s.arguments.is_none()))
}
impl<'a> Visit<'a> for Direct<'a> {
    fn visit_type_path(&mut self, t: &'a syn::TypePath) {
        if t.qself.is_none()
            && let Some(last) = t.path.segments.last()
            && let syn::PathArguments::AngleBracketed(args) = &last.arguments
            && args.args.len() == 1
            && let Some(syn::GenericArgument::Type(syn::Type::Slice(slice))) = args.args.first()
        {
            self.types.insert(key(&t.span().byte_range()), slice);
        }
        syn::visit::visit_type_path(self, t);
    }
    fn visit_expr_call(&mut self, call: &'a syn::ExprCall) {
        if plain(call) {
            self.calls.insert(key(&call.span().byte_range()), call);
        }
        syn::visit::visit_expr_call(self, call);
    }
    fn visit_expr_method_call(&mut self, call: &'a syn::ExprMethodCall) {
        if call.attrs.is_empty() && call.turbofish.is_none() && call.args.is_empty() && call.method == "as_ptr" {
            self.receivers.insert(key(&call.span().byte_range()), &call.receiver);
        }
        syn::visit::visit_expr_method_call(self, call);
    }
}
impl Direct<'_> {
    fn retain(&self, site: &Site) -> Result<(String, Range<usize>, &'static str)> {
        let at = key(&site.range);
        match site.operation.as_str() {
            "type" => {
                let t = self.types.get(&at).context("indirect non-null slice type")?;
                Ok((format!("::{NAME}::Slice<"), t.elem.span().byte_range(), ">"))
            }
            "data" => {
                let receiver = self.receivers.get(&at).context("indirect raw slice pointer")?;
                Ok((format!("::{NAME}::data("), receiver.span().byte_range(), ")"))
            }
            op => {
                let mut call = *self.calls.get(&at).context("indirect slice pointer constructor")?;
                if op == "raw" {
                    ensure!(call.args.len() == 1, "wrong wide pointer arity");
                    let syn::Expr::Call(inner) = &call.args[0] else { bail!("expected direct slice constructor") };
                    ensure!(plain(inner), "indirect wide slice construction");
                    call = inner;
                }
                let arity = if op == "parts" || op == "raw" { 2 } else { 1 };
                ensure!(call.args.len() == arity, "invalid slice pointer argument count");
                Ok((format!("::{NAME}::{op}"), call.func.span().byte_range().end..call.span().byte_range().end, ""))
            }
        }
    }
}

// Sort parents first. For a direct chain such as constructing a slice
// pointer, taking its raw address and immediately casting it, the new
// outer call wraps the rewritten inner call. Never duplicate an argument.
struct Output<'a> {
    source: &'a str,
    direct: Direct<'a>,
    pending: &'a [Site],
    text: String,
    expected: Vec<Site>,
}
impl Output<'_> {
    fn copy(&mut self, range: Range<usize>) -> Result<()> {
        self.text.push_str(self.source.get(range).context("invalid slice pointer source range")?);
        Ok(())
    }
    fn render(&mut self, range: Range<usize>) -> Result<()> {
        let mut first = range.start;
        while let Some((site, tail)) = self.pending.split_first() {
            if site.range.start >= range.end {
                break;
            }
            ensure!(site.range.start >= first && site.range.end <= range.end, "overlapping slice pointer edits");
            self.copy(first..site.range.start)?;
            let (prefix, keep, suffix) = self.direct.retain(site)?;
            ensure!(
                site.range.start <= keep.start && keep.end <= site.range.end && !keep.is_empty(),
                "invalid slice pointer operand"
            );
            self.pending = tail;
            let start = self.text.len();
            self.text.push_str(&prefix);
            self.render(keep)?;
            self.text.push_str(suffix);
            self.expected.push(Site { range: start..self.text.len(), ..site.clone() });
            first = site.range.end;
        }
        self.copy(first..range.end)
    }
}
fn rewrite(src: &Path, plan: &Plan) -> Result<(Plan, Vec<Value>)> {
    let mut expected = Plan::new();
    let mut log = vec![];
    for (file, sites) in plan {
        let text = fs::read_to_string(file)?;
        ensure!(!text.starts_with('\u{feff}'), "byte order mark in slice pointer source");
        let ast = syn::parse_file(&text)?;
        let mut direct = Direct::default();
        direct.visit_file(&ast);
        let mut out = Output { source: &text, direct, pending: sites, text: String::new(), expected: Vec::new() };
        out.render(0..text.len())?;
        ensure!(out.pending.is_empty(), "slice pointer edits past end of file");
        expected.insert(file.clone(), out.expected);
        for site in sites {
            log.push(json!({"file":file.strip_prefix(src)?,"byte":site.range.start,"end":site.range.end,
                "operation":site.operation,"detail":site.detail,
                "original_sha256":digest_bytes(&text.as_bytes()[site.range.clone()])}));
        }
        fs::write(file, out.text)?;
    }
    ordered(&mut expected)?;
    Ok((expected, log))
}

pub fn apply(root: &Path, src: &Path, id: &str, p: &Package, r: &Resolver<'_>, rows: &str) -> Result<(String, Value)> {
    ensure!(p.edition != "2015", "non-null slice pointers require the extern prelude");
    let edits = plan(src, rows, false)?;
    let (extra, _) = TestScope::inspect(id, p, r, || r.discover_mode(id, p, src, !p.test))?;
    let extra = extra.context("non-null slice pointers require both library and test data")?;
    ensure!(!edits.is_empty() && edits == plan(src, &extra, false)?, "different slice pointer uses under cfg(test)");
    let mut files = vec![];
    crate::specialize::files(src, &mut files)?;
    for file in files {
        ensure!(!fs::read_to_string(file)?.contains(NAME), "slice pointer helper name collision");
    }
    let before = r.forward(id, p, src, false)?;
    let tests = r.forward(id, p, src, true)?;
    let imports = Inventory::capture(edits.keys().cloned().collect(), id, p, src, r)?;
    let (expected, log) = rewrite(src, &edits)?;
    let (label, support) = library::publish(root)?;
    let manifest = src.parent().context("missing slice pointer package")?.join(MANIFEST);
    crate::save_json(&manifest, &support)?;
    let removed = imports.clean(id, p, src, r)?;
    let mut after = vec![];
    for test in [false, true] {
        r.check_lints(id, p, src, test)?;
        let facts = r.discover_mode(id, p, src, test)?;
        ensure!(plan(src, &facts, true)? == expected, "changed slice pointer type, cast or construction");
        after.push(r.forward(id, p, src, test)?);
    }
    let tracked = crate::script::check_forward_locations(&p.src, src, &before, Some(&tests), &after)?;
    Ok((
        label,
        json!({"rule":"non-null slice pointers","classification":"experimental","tracked_references":tracked,
        "sites":log,"support":support,"removed_imports":removed,
        "limit":"Retains the data pointer and element count. Raw projections require an immediate thin cast. The helper's contracts do not discharge callers' obligations for non-null addresses, extent, initialization or borrowing."}),
    ))
}

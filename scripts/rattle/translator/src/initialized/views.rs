//! Lower complete, resolved slice conversion functions. The source and
//! result must differ only by one MaybeUninit layer. Capture the length
//! before taking a mutable data pointer, and never read the elements.
use super::{Inventory, Package, Path, PathBuf, Resolver, Result, Value, at, ensure, fs, json};
use anyhow::{Context, bail};
use std::{collections::BTreeMap, ops::Range};
use syn::{Expr, Stmt, spanned::Spanned, visit::Visit};

#[cfg(test)]
mod tests;

const COUNT: &str = "__rattle_view_len";

#[derive(Debug, PartialEq, Eq)]
struct View {
    path: PathBuf,
    body: Range<usize>,
    mutable: bool,
    conversion: String,
    element: String,
}
type Views = BTreeMap<String, View>;

fn inventory(src: &Path, records: &str, phase: &str) -> Result<Views> {
    let mut result = Views::new();
    for line in records.lines().filter(|s| s.starts_with("slice_view\t")) {
        let fields = line.split('\t').collect::<Vec<_>>();
        let ["slice_view", stage, lo, hi, owner, kind, direction, ty] = fields.as_slice() else {
            bail!("invalid slice view evidence")
        };
        ensure!(matches!(*stage, "original" | "converted"), "unknown slice view phase");
        if *stage != phase {
            continue;
        }
        let (path, start) = at(src, lo)?;
        let (other, end) = at(src, hi)?;
        ensure!(
            path == other
                && start < end
                && matches!(*kind, "mut" | "shared")
                && matches!(*direction, "as_uninit" | "assume_init"),
            "invalid slice view"
        );
        let view = View {
            path,
            body: start..end,
            mutable: *kind == "mut",
            conversion: (*direction).into(),
            element: (*ty).into(),
        };
        ensure!(result.insert((*owner).into(), view).is_none(), "ambiguous slice view function");
    }
    Ok(result)
}

#[derive(Default)]
struct Functions<'a>(BTreeMap<usize, &'a syn::ItemFn>);
impl<'a> Visit<'a> for Functions<'a> {
    fn visit_item_fn(&mut self, f: &'a syn::ItemFn) {
        self.0.insert(f.block.span().byte_range().start, f);
        syn::visit::visit_item_fn(self, f);
    }
}

fn bare(e: &Expr) -> Option<&syn::Ident> {
    let Expr::Path(path) = e else { return None };
    if !path.attrs.is_empty() || path.qself.is_some() {
        return None;
    }
    path.path.get_ident()
}
fn direct(pat: &syn::Pat) -> Option<&syn::Ident> {
    let syn::Pat::Ident(i) = pat else { return None };
    (i.by_ref.is_none() && i.mutability.is_none() && i.subpat.is_none() && i.attrs.is_empty()).then_some(&i.ident)
}

fn edits(f: &syn::ItemFn, view: &View) -> Option<[(Range<usize>, String); 2]> {
    if f.block.span().byte_range() != view.body
        || f.sig.inputs.len() != 1
        || f.sig.abi.is_some()
        || f.sig.asyncness.is_some()
        || f.sig.variadic.is_some()
    {
        return None;
    }
    let syn::FnArg::Typed(param) = f.sig.inputs.first()? else { return None };
    let slice = direct(&param.pat)?;
    let [Stmt::Local(local), Stmt::Expr(Expr::Unsafe(block), None)] = f.block.stmts.as_slice() else { return None };
    let data = direct(&local.pat)?;
    let init = local.init.as_ref()?;
    let Expr::Cast(cast) = init.expr.as_ref() else { return None };
    let Expr::Call(call) = cast.expr.as_ref() else { return None };
    let Expr::Path(path) = call.func.as_ref() else { return None };
    let [Stmt::Expr(Expr::Reference(borrow), None)] = block.block.stmts.as_slice() else { return None };
    let Expr::Unary(deref) = borrow.expr.as_ref() else { return None };
    if !local.attrs.is_empty()
        || init.diverge.is_some()
        || !cast.attrs.is_empty()
        || !call.attrs.is_empty()
        || !path.attrs.is_empty()
        || path.qself.is_some()
        || call.args.len() != 1
        || bare(call.args.first()?)? != slice
        || !block.attrs.is_empty()
        || !borrow.attrs.is_empty()
        || !deref.attrs.is_empty()
        || !matches!(deref.op, syn::UnOp::Deref(_))
        || bare(&deref.expr)? != data
        || borrow.mutability.is_some() != view.mutable
    {
        return None;
    }
    let (getter, suffix) = if view.mutable { ("as_mut_ptr", "_mut") } else { ("as_ptr", "") };
    let first = format!("let {COUNT} = {slice}.len(); let {data} = {slice}.{getter}().cast();");
    let last = format!("::core::slice::from_raw_parts{suffix}({data}, {COUNT})");
    Some([(borrow.span().byte_range(), last), (local.span().byte_range(), first)])
}

pub(crate) fn apply(src: &Path, id: &str, p: &Package, r: &Resolver<'_>, rows: &str) -> Result<Value> {
    let plan = inventory(src, rows, "original")?;
    ensure!(
        !plan.is_empty() && plan == inventory(src, &r.discover_mode(id, p, src, !p.test)?, "original")?,
        "slice views differ under cfg(test)"
    );
    crate::script::check_staged_locations(src, id, p, r)?;
    let mut files = BTreeMap::<_, Vec<_>>::new();
    for (name, site) in &plan {
        files.entry(site.path.clone()).or_default().push((name, site));
    }
    let imports = Inventory::capture(files.keys().cloned().collect(), id, p, src, r)?;
    let mut reports = Vec::new();
    for (path, mut functions) in files {
        let mut text = fs::read_to_string(&path)?;
        ensure!(!text.contains(COUNT), "slice count name collision");
        let tree = syn::parse_file(&text)?;
        let mut syntax = Functions::default();
        syntax.visit_file(&tree);
        functions.sort_by_key(|(_, site)| std::cmp::Reverse(site.body.start));
        let mut limit = text.len();
        for (owner, site) in functions {
            let changes = syntax
                .0
                .get(&site.body.start)
                .and_then(|f| edits(f, site))
                .context("expected direct slice pointer conversion")?;
            ensure!(site.body.end <= limit, "overlapping slice view edits");
            let mut evidence = vec![];
            for (range, after) in changes {
                ensure!(
                    range.start >= site.body.start && range.end <= site.body.end && range.end <= limit,
                    "unexpected slice view range"
                );
                let before = text.get(range.clone()).context("invalid slice view source")?;
                ensure!(
                    !before.contains("/*") && !before.contains("//") && !before.contains(['#', '!']),
                    "nested tokens in slice view"
                );
                evidence.push(json!({"byte":range.start,"before":before,"after":after}));
                limit = range.start;
                text.replace_range(range, &after);
            }
            limit = site.body.start;
            reports.push(json!({"file":path.strip_prefix(src)?,"function":owner,"mutable":site.mutable,
                "conversion":site.conversion,"element":site.element,"edits":evidence}));
        }
        fs::write(path, text)?;
    }
    let removed = imports.clean(id, p, src, r)?;
    for test in [false, true] {
        r.check_lints(id, p, src, test)?;
        let out = inventory(src, &r.discover_mode(id, p, src, test)?, "converted")?;
        for (name, before) in &plan {
            let now = out.get(name).context("missing resolved slice reconstruction")?;
            ensure!(
                now.path == before.path
                    && now.conversion == before.conversion
                    && now.mutable == before.mutable
                    && now.element == before.element,
                "slice view changed type or direction"
            );
        }
    }
    Ok(json!({"rule":"slice pointer views","classification":"experimental","checked":["library","test"],
        "sites":reports,"removed_imports":removed,
        "verification":"rustc resolved the original raw slice cast and the new length, data pointer, cast and slice construction on the same argument.",
        "limit":"The original unsafe obligations still apply. Every element must be initialized before viewing as T or returning a mutable borrow to the caller as initialized."}))
}

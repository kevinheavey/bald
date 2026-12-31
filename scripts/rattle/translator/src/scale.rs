//! Keep a closed, overflow-checked width calculation in an inlined const
//! function. Re-resolve each comparison and raw pointer step after rewriting.
use crate::{graph::Package, resolve::Resolver, storage::at};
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

#[derive(Default, Debug, PartialEq, Eq)]
struct Scale {
    source: String,
    factor: u64,
    values: String,
    uses: BTreeMap<usize, String>,
}
type Plan = BTreeMap<PathBuf, BTreeMap<usize, Scale>>;

fn plan(src: &Path, rows: &str, after: bool) -> Result<Plan> {
    let mut plan = Plan::new();
    let mut patterns = BTreeSet::new();
    for row in rows.lines() {
        if let Some(site) = row.strip_prefix("pattern\t") {
            patterns.insert(site);
        }
    }
    let tag = if after { "scaled_function\t" } else { "scaled_constant\t" };
    for text in rows.lines().filter_map(|row| row.strip_prefix(tag)) {
        let fields = text.split('\t').collect::<Vec<_>>();
        let [decl, site, usage, factor, source, values] = fields.as_slice() else { bail!("invalid width evidence") };
        ensure!(!patterns.contains(decl), "width used in a pattern");
        let (file, pos) = at(src, decl)?;
        let (other, offset) = at(src, site)?;
        ensure!(other == file, "width used across files");
        let scale = plan.entry(file).or_default().entry(pos).or_insert(Scale {
            source: source.to_string(),
            factor: factor.parse()?,
            values: values.to_string(),
            uses: BTreeMap::new(),
        });
        ensure!(
            scale.source == *source
                && scale.factor == factor.parse::<u64>()?
                && scale.values == *values
                && scale.uses.insert(offset, usage.to_string()).is_none(),
            "inconsistent width uses"
        );
    }
    Ok(plan)
}

#[derive(Default)]
struct Syntax<'s> {
    constants: BTreeMap<usize, &'s syn::ImplItemConst>,
    paths: BTreeMap<usize, &'s syn::ExprPath>,
}
impl<'s> Visit<'s> for Syntax<'s> {
    fn visit_impl_item_const(&mut self, c: &'s syn::ImplItemConst) {
        self.constants.insert(c.ident.span().byte_range().start, c);
        syn::visit::visit_impl_item_const(self, c)
    }
    fn visit_expr_path(&mut self, p: &'s syn::ExprPath) {
        self.paths.insert(p.span().byte_range().start, p);
        syn::visit::visit_expr_path(self, p)
    }
}

const PREFIX: &str = "#[inline(always)] const fn ";

fn rewrite(src: &Path, plan: Plan) -> Result<(Plan, Vec<Value>)> {
    let mut expected = Plan::new();
    let mut events = vec![];
    for (path, items) in plan {
        let mut text = fs::read_to_string(&path)?;
        let tree = syn::parse_file(&text)?;
        let mut syntax = Syntax::default();
        syntax.visit_file(&tree);
        let mut edits = Vec::<(Range<usize>, String)>::new();
        let mut shifts = vec![];
        let mut next = vec![];
        for (index, (at, scale)) in items.into_iter().enumerate() {
            let item = syntax.constants.get(&at).context("unsupported generic width declaration")?;
            ensure!(
                matches!(item.vis, syn::Visibility::Inherited)
                    && item.defaultness.is_none()
                    && item.attrs.iter().all(|a| a.path().is_ident("doc"))
                    && item.generics.params.is_empty()
                    && item.generics.where_clause.is_none()
                    && matches!(&item.ty,syn::Type::Path(t) if t.qself.is_none() && t.path.is_ident("usize")),
                "expected private usize width"
            );
            let extent = item.const_token.span.byte_range().start..item.semi_token.span.byte_range().end;
            let old = text.get(extent.clone()).context("bad width coordinates")?;
            ensure!(
                old.is_ascii()
                    && !old.contains(['\n', '\r', '\t', '/', '#', '!'])
                    && text[extent.end..].split('\n').next().unwrap_or("").trim().is_empty(),
                "observable generic width declaration"
            );
            let name = format!("__sc{index}");
            let expression = text.get(item.expr.span().byte_range()).context("bad width expression")?;
            let method = format!("{PREFIX}{name}() -> usize {{ {expression} }}");
            let head = extent.start + PREFIX.len();
            shifts.push((extent.end, method.len() as isize - old.len() as isize));
            edits.push((extent, method));
            let mut calls = vec![];
            for (&offset, context) in &scale.uses {
                let expr = syntax.paths.get(&offset).context("unsupported width syntax")?;
                let range = expr.span().byte_range();
                let usage = text.get(range.clone()).context("bad width use")?;
                let call = format!("Self::{name}()");
                ensure!(
                    usage == format!("Self::{}", item.ident) && call.len() <= usage.len() && expr.attrs.is_empty(),
                    "expected direct Self width reference"
                );
                edits.push((range, format!("{call:width$}", width = usage.len())));
                calls.push(json!({"byte":offset,"context":context}));
            }
            events.push(json!({"file":path.strip_prefix(src)?,"byte":at,"helper":name,
                "factor":scale.factor,"source":scale.source,"implementations":scale.values,"calls":calls}));
            next.push((head, scale));
        }
        // A declaration grows on its own line. All uses keep their exact
        // width. Shift only the byte positions of subsequent source lines.
        let adjusted = |x: usize| -> Result<usize> {
            let delta = shifts.iter().filter(|(end, _)| *end <= x).map(|(_, delta)| *delta).sum::<isize>();
            x.checked_add_signed(delta).context("width coordinate overflow")
        };
        for (head, mut scale) in next {
            scale.uses =
                scale.uses.into_iter().map(|(site, context)| Ok((adjusted(site)?, context))).collect::<Result<_>>()?;
            expected.entry(path.clone()).or_default().insert(adjusted(head)?, scale);
        }
        edits.sort_by_key(|(range, _)| range.start);
        let mut end = text.len();
        for (range, code) in edits.into_iter().rev() {
            ensure!(range.end <= end, "overlapping width edits");
            end = range.start;
            text.replace_range(range, &code);
        }
        fs::write(path, text)?;
    }
    Ok((expected, events))
}

pub fn apply(src: &Path, id: &str, p: &Package, r: &Resolver<'_>, rows: &str) -> Result<Value> {
    let edits = plan(src, rows, false)?;
    let other = r.discover_mode(id, p, src, !p.test)?;
    ensure!(!edits.is_empty() && edits == plan(src, &other, false)?, "generic widths differ under cfg(test)");
    let mut files = vec![];
    crate::specialize::files(src, &mut files)?;
    for file in files {
        ensure!(
            !fs::read_to_string(file)?.split(|c: char| c != '_' && !c.is_alphanumeric()).any(|word| word
                .strip_prefix("__sc")
                .is_some_and(|s| !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit()))),
            "width method name collision"
        );
    }
    let lib = r.forward(id, p, src, false)?;
    let tests = r.forward(id, p, src, true)?;
    let (expected, sites) = rewrite(src, edits)?;
    let mut after = vec![];
    for test in [false, true] {
        r.check_lints(id, p, src, test)?;
        let rows = r.discover_mode(id, p, src, test)?;
        ensure!(
            plan(src, &rows, true)? == expected && plan(src, &rows, false)?.is_empty(),
            "width resolution or values changed"
        );
        after.push(r.forward(id, p, src, test)?);
    }
    let tracked = crate::script::check_forward_locations(&p.src, src, &lib, Some(&tests), &after)?;
    Ok(json!({"rule":"scaled generic widths","classification":"experimental","tracked_references":tracked,
        "sites":sites,"limit":"Only by-value usize comparisons and raw pointer steps. Every local implementation has a concrete width and a checked product."}))
}

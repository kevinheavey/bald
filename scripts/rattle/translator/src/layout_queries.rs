//! Private associated constants built from total generic layout queries.
//! Preserve every expression and re-resolve each call to it. A trait
//! function is never used in a const context, or with an override.
use crate::{graph::Package, reports::digest_bytes, resolve::Resolver, storage::at};
use anyhow::{Context, Result, bail, ensure};
use serde_json::{Value, json};
use std::{
    collections::BTreeMap,
    fs,
    ops::Range,
    path::{Path, PathBuf},
};
use syn::{Expr, ImplItemConst, TraitItemConst, spanned::Spanned, visit::Visit};

#[cfg(test)]
mod tests;

const PREFIX: &str = "__rt_layout_query_";

#[derive(Debug, Eq, PartialEq, Clone)]
struct Site {
    file: PathBuf,
    byte: usize,
    trait_default: bool,
    drop_guard: bool,
    ty: String,
    reads: BTreeMap<usize, usize>,
}

#[derive(Default, Debug, Eq, PartialEq)]
struct Inventory {
    sites: BTreeMap<String, Site>,
    // DefPathHash includes the crate ID. Compare each build with itself.
    resolved: BTreeMap<String, Vec<String>>,
}

fn read(src: &Path, facts: &str, after: bool) -> Result<Inventory> {
    let mut inventory = Inventory::default();
    for line in facts.lines().filter(|s| s.starts_with("layout_query\t") || s.starts_with("layout_read\t")) {
        let fields = line.split('\t').collect::<Vec<_>>();
        match fields.as_slice() {
            ["layout_query", phase, key, kind, loc, ty, id, ops, usage] => {
                ensure!(
                    *usage != "observable",
                    "observable needs_drop value in {key} at {loc}. Rattle can return true where Rust returns false. Only direct cleanup guards can move"
                );
                ensure!(
                    phase.parse::<bool>()? == after
                        && matches!(*kind, "trait" | "inherent")
                        && matches!(*usage, "layout" | "guard"),
                    "unexpected or pre-existing layout function"
                );
                let (file, byte) = at(src, loc)?;
                let site = Site {
                    file,
                    byte,
                    trait_default: *kind == "trait",
                    drop_guard: *usage == "guard",
                    ty: ty.to_string(),
                    reads: BTreeMap::new(),
                };
                ensure!(inventory.sites.insert(key.to_string(), site).is_none(), "ambiguous layout query {key}");
                inventory.resolved.insert(key.to_string(), vec![format!("{id}\t{ops}")]);
            }
            ["layout_read", phase, key, loc, last, owner, args, ty] => {
                let site = inventory.sites.get_mut(*key).context("missing layout query")?;
                let (file, start) = at(src, loc)?;
                let (end_file, end) = at(src, last)?;
                ensure!(
                    phase.parse::<bool>()? == after
                        && file == site.file
                        && end_file == file
                        && start < end
                        && site.ty == *ty
                        && site.reads.insert(start, end).is_none(),
                    "ambiguous, cross-file or unresolved layout access"
                );
                inventory.resolved.get_mut(*key).unwrap().push(format!("{owner}\t{args}\t{ty}"));
            }
            _ => bail!("bad generic layout record"),
        }
    }
    ensure!(inventory.sites.values().all(|s| !s.reads.is_empty()), "unreferenced generic layout");
    Ok(inventory)
}

#[derive(Default)]
struct Sites<'a> {
    constants: BTreeMap<usize, &'a ImplItemConst>,
    defaults: BTreeMap<usize, &'a TraitItemConst>,
    reads: BTreeMap<usize, &'a syn::ExprPath>,
}
impl<'a> Visit<'a> for Sites<'a> {
    fn visit_impl_item_const(&mut self, c: &'a ImplItemConst) {
        self.constants.insert(c.ident.span().byte_range().start, c);
    }
    fn visit_trait_item_const(&mut self, c: &'a TraitItemConst) {
        self.defaults.insert(c.ident.span().byte_range().start, c);
    }
    fn visit_expr_path(&mut self, e: &'a syn::ExprPath) {
        self.reads.insert(e.span().byte_range().start, e);
    }
}

struct Edit {
    range: Range<usize>,
    value: String,
    key: String,
    // Position of the inserted function name in a declaration.
    ident: Option<usize>,
}
impl Site {
    fn method(&self, key: &str, input: &str, syntax: &Sites<'_>) -> Result<Vec<Edit>> {
        let (scope, name) = key.rsplit_once("::").context("bad layout key")?;
        let generated = format!("{PREFIX}{}", name.to_ascii_lowercase());
        let docs = |a: &syn::Attribute| a.path().is_ident("doc");
        let (start, end, ty, body, visibility): (_, _, _, &Expr, _) = if self.trait_default {
            let decl = syntax.defaults.get(&self.byte).context("missing direct trait layout declaration")?;
            ensure!(
                decl.ident == name
                    && decl.generics.params.is_empty()
                    && decl.generics.where_clause.is_none()
                    && decl.attrs.iter().all(docs),
                "conditional or generic layout declaration"
            );
            syn::parse_str::<syn::Path>(&format!("crate{scope}")).context("unnamable layout trait")?;
            (
                decl.const_token.span.byte_range().start,
                decl.semi_token.span.byte_range().end,
                &decl.ty,
                &decl.default.as_ref().context("required layout constant")?.1,
                "",
            )
        } else {
            let decl = syntax.constants.get(&self.byte).context("missing direct inherent layout declaration")?;
            ensure!(
                decl.ident == name
                    && decl.generics.params.is_empty()
                    && decl.generics.where_clause.is_none()
                    && decl.attrs.iter().all(docs)
                    && decl.defaultness.is_none()
                    && !matches!(decl.vis, syn::Visibility::Public(_)),
                "conditional, public or generic layout declaration"
            );
            let keyword = decl.const_token.span.byte_range().start;
            let start = if matches!(decl.vis, syn::Visibility::Inherited) {
                keyword
            } else {
                decl.vis.span().byte_range().start
            };
            (start, decl.semi_token.span.byte_range().end, &decl.ty, &decl.expr, &input[start..keyword])
        };
        let ty = input.get(ty.span().byte_range()).context("missing layout result type")?;
        let expr = input.get(body.span().byte_range()).context("missing layout expression")?;
        let qualifier = if self.trait_default { "" } else { "const " };
        let head = format!("#[inline(always)] {visibility}{qualifier}fn ");
        let replacement = format!("{head}{generated}() -> {ty} {{ {expr} }}");
        ensure!(
            input[start..end].matches('\n').count() == replacement.matches('\n').count(),
            "unsupported line change in generic layout declaration"
        );
        let mut edits =
            vec![Edit { range: start..end, value: replacement, key: key.to_string(), ident: Some(head.len()) }];
        for (&start, &end) in &self.reads {
            let path = syntax.reads.get(&start).context("missing direct layout access")?;
            let parts = &path.path.segments;
            ensure!(
                path.span().byte_range().end == end
                    && path.qself.is_none()
                    && path.attrs.is_empty()
                    && path.path.leading_colon.is_none()
                    && parts.len() == 2
                    && parts[1].ident == name
                    && parts.iter().all(|p| p.arguments.is_none()),
                "unexpected layout access syntax"
            );
            let receiver = &parts[0].ident;
            ensure!(input.get(start..end) == Some(&format!("{receiver}::{name}")), "unsupported layout access trivia");
            let value = if self.trait_default {
                format!("<{receiver} as crate{scope}>::{generated}()")
            } else {
                ensure!(receiver == "Self", "expected an inherent Self layout access");
                format!("Self::{generated}()")
            };
            edits.push(Edit { range: start..end, value, key: key.to_string(), ident: None });
        }
        Ok(edits)
    }
}

fn rewrite(src: &Path, sites: &BTreeMap<String, Site>) -> Result<(BTreeMap<String, Site>, Vec<Value>)> {
    let mut expected = sites.clone();
    let mut by_file = BTreeMap::<&Path, Vec<&String>>::new();
    for (key, site) in sites {
        by_file.entry(&site.file).or_default().push(key)
    }
    let mut changes = vec![];
    for (file, keys) in by_file {
        let input = fs::read_to_string(file)?;
        ensure!(!input.contains(PREFIX), "layout function namespace already used");
        let syntax = syn::parse_file(&input)?;
        let mut items = Sites::default();
        items.visit_file(&syntax);
        let mut edits = vec![];
        for key in keys {
            let site = &sites[key];
            let moves = site.method(key, &input, &items)?;
            changes.push(json!({"constant":key,"file":file.strip_prefix(src)?,"byte":site.byte,
                "result":site.ty,"trait_default":site.trait_default,"drop_guard":site.drop_guard,"method":moves[0].value,
                "reads":site.reads.keys().collect::<Vec<_>>()}));
            expected.get_mut(key).unwrap().reads.clear();
            edits.extend(moves);
        }
        edits.sort_by_key(|e| e.range.start);
        let mut output = String::new();
        let mut at = 0;
        for edit in edits {
            output.push_str(input.get(at..edit.range.start).context("overlapping layout edits")?);
            let site = expected.get_mut(&edit.key).unwrap();
            let start = output.len();
            output.push_str(&edit.value);
            if let Some(offset) = edit.ident {
                site.byte = start + offset;
            } else {
                site.reads.insert(start, output.len());
            }
            at = edit.range.end;
        }
        output.push_str(&input[at..]);
        syn::parse_file(&output)?;
        fs::write(file, output)?;
    }
    Ok((expected, changes))
}

pub fn apply(src: &Path, id: &str, p: &Package, r: &Resolver<'_>, rows: &str) -> Result<Option<Value>> {
    if !rows.lines().any(|s| s.starts_with("layout_query\tfalse\t")) {
        return Ok(None);
    }
    let chosen = read(src, rows, false)?;
    let other = read(src, &r.discover_mode(id, p, src, !p.test)?, false)?;
    ensure!(chosen.sites == other.sites, "generic layout sites differ under cfg(test)");
    let before = if p.test { [other, chosen] } else { [chosen, other] };
    let calls = [r.forward(id, p, src, false)?, r.forward(id, p, src, true)?];
    let (expected, changes) = rewrite(src, &before[0].sites)?;
    let mut after = vec![];
    let mut stamps = vec![];
    for (test, old) in [false, true].into_iter().zip(&before) {
        r.check_lints(id, p, src, test)?;
        let actual = read(src, &r.discover_mode(id, p, src, test)?, true)?;
        ensure!(actual.sites == expected, "generic layout declarations or reads changed");
        ensure!(actual.resolved == old.resolved, "generic layout resolution changed");
        stamps.push(digest_bytes(&serde_json::to_vec(&actual.resolved)?));
        after.push(r.forward(id, p, src, test)?);
    }
    let tracked = crate::script::check_forward_locations(&p.src, src, &calls[0], Some(&calls[1]), &after)?;
    let limit = if expected.values().any(|s| s.drop_guard) {
        "Rattle needs_drop may return true for extra types. Checked the cleanup calls. Compare iteration, callbacks and other effects on each consumer."
    } else {
        "Private total layout queries only. Trait defaults require no overrides or constant-context reads. Check layout with the actual consumer types."
    };
    Ok(Some(json!({"rule":"generic layout queries","classification":"experimental","sites":changes,
        "tracked_references":tracked,"resolution_sha256":{"library":stamps[0],"test":stamps[1]},
        "verification":"Rust resolved the same layout operations, arguments, owners and result types at every recorded use in library and test builds.",
        "limit":limit})))
}

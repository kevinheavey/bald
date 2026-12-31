//! Rattle cannot evaluate arithmetic on Self projections in a trait
//! default. Keep the expression in each inheriting concrete impl, with
//! every projection qualified by the trait rustc selected at the source.
use crate::{graph::Package, resolve::Resolver, storage::at};
use anyhow::{Context, Result, bail, ensure};
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Path, PathBuf},
};
use syn::{Expr, ItemImpl, TraitItemConst, spanned::Spanned, visit::Visit};

#[cfg(test)]
mod tests;

#[derive(Debug, PartialEq, Eq)]
struct Declaration {
    file: PathBuf,
    byte: usize,
    refs: BTreeMap<usize, (usize, String, String)>,
}
type Plan = BTreeMap<String, Declaration>;

fn plan(src: &Path, rows: &str) -> Result<Plan> {
    let mut plan = Plan::new();
    for row in rows.lines().filter_map(|s| s.strip_prefix("integer_default\t")) {
        let fields = row.split('\t').collect::<Vec<_>>();
        let [key, site, first, last, parent, member] = fields.as_slice() else { bail!("invalid integer default") };
        let (file, byte) = at(src, site)?;
        let (start_file, start) = at(src, first)?;
        let (end_file, end) = at(src, last)?;
        let decl = plan.entry(key.to_string()).or_insert_with(|| Declaration {
            file: file.clone(),
            byte,
            refs: BTreeMap::new(),
        });
        ensure!(
            file == start_file
                && file == end_file
                && byte < start
                && start < end
                && decl.file == file
                && decl.byte == byte,
            "ambiguous integer default locations"
        );
        ensure!(
            parent.starts_with("::") && syn::parse_str::<syn::Path>(&format!("crate{parent}")).is_ok(),
            "unnameable integer default trait"
        );
        ensure!(
            decl.refs.insert(start, (end, parent.to_string(), member.to_string())).is_none(),
            "duplicate integer projection"
        );
    }
    Ok(plan)
}

#[derive(Debug, Ord, PartialOrd, PartialEq, Eq)]
struct Instance {
    file: PathBuf,
    byte: usize,
    receiver: String,
    ty: String,
    bits: u128,
    provided: bool,
}
type Values = BTreeMap<(String, String), Instance>;

fn read(src: &Path, rows: &str, plan: &Plan) -> Result<Values> {
    let rows = rows.strip_suffix("complete\n").context("incomplete integer constant evaluation")?;
    let mut values = Values::new();
    let mut sites = BTreeSet::new();
    for row in rows.lines() {
        let fields = row.split('\t').collect::<Vec<_>>();
        let ["value", key, hash, site, receiver, ty, bits, provided] = fields.as_slice() else {
            bail!("invalid integer constant evaluation")
        };
        let (file, byte) = at(src, site)?;
        ensure!(
            plan.get(*key).is_some_and(|d| d.file == file) && sites.insert((*key, file.clone(), byte)),
            "expanded, duplicate or cross-file integer default"
        );
        let v = Instance {
            file,
            byte,
            receiver: receiver.to_string(),
            ty: ty.to_string(),
            bits: bits.parse()?,
            provided: provided.parse()?,
        };
        ensure!(values.insert((key.to_string(), hash.to_string()), v).is_none(), "duplicate integer implementation");
    }
    ensure!(plan.keys().all(|key| values.keys().any(|(k, _)| k == key)), "missing integer implementations");
    Ok(values)
}

fn inventory(values: &Values) -> BTreeSet<(&str, &Instance)> {
    values.iter().map(|((key, _), value)| (key.as_str(), value)).collect()
}

fn verify(before: &Values, after: &Values) -> Result<()> {
    ensure!(before.keys().eq(after.keys()), "integer implementation identity changed");
    for (key, old) in before {
        let new = &after[key];
        ensure!(
            new.provided
                && old.file == new.file
                && old.receiver == new.receiver
                && old.ty == new.ty
                && old.bits == new.bits,
            "integer default changed for {} on {}",
            key.0,
            old.receiver
        );
    }
    Ok(())
}

#[derive(Default)]
struct Items<'a> {
    decls: BTreeMap<usize, &'a TraitItemConst>,
    impls: BTreeMap<usize, &'a ItemImpl>,
}
impl<'a> Visit<'a> for Items<'a> {
    fn visit_trait_item_const(&mut self, item: &'a TraitItemConst) {
        self.decls.insert(item.ident.span().byte_range().start, item);
    }
    fn visit_item_impl(&mut self, item: &'a ItemImpl) {
        self.impls.insert(item.impl_token.span().byte_range().start, item);
    }
}

fn integer(name: &str) -> bool {
    matches!(name, "u8" | "u16" | "u32" | "u64" | "u128" | "usize" | "i8" | "i16" | "i32" | "i64" | "i128" | "isize")
}

fn projections(expr: &Expr, input: &str, decl: &Declaration, refs: &mut BTreeSet<usize>) -> Result<()> {
    match expr {
        Expr::Binary(e) if e.attrs.is_empty() => {
            projections(&e.left, input, decl, refs)?;
            projections(&e.right, input, decl, refs)
        }
        Expr::Unary(e) if e.attrs.is_empty() => projections(&e.expr, input, decl, refs),
        Expr::Paren(e) if e.attrs.is_empty() => projections(&e.expr, input, decl, refs),
        Expr::Cast(e) if e.attrs.is_empty() && input.get(e.ty.span().byte_range()).is_some_and(integer) => {
            projections(&e.expr, input, decl, refs)
        }
        Expr::Lit(e) if e.attrs.is_empty() && matches!(e.lit, syn::Lit::Int(_)) => Ok(()),
        Expr::Path(e) if e.attrs.is_empty() && e.qself.is_none() => {
            let range = e.span().byte_range();
            let (end, _, member) = decl.refs.get(&range.start).context("unresolved integer projection")?;
            ensure!(
                range.end == *end && refs.insert(range.start) && input.get(range) == Some(&format!("Self::{member}")),
                "unsupported integer projection syntax"
            );
            Ok(())
        }
        _ => bail!("unsupported integer default expression"),
    }
}

fn rewrite(src: &Path, plan: &Plan, before: &Values) -> Result<Vec<Value>> {
    let mut sites = vec![];
    for file in plan.values().map(|d| &d.file).collect::<BTreeSet<_>>() {
        let input = fs::read_to_string(file)?;
        let parsed = syn::parse_file(&input)?;
        let mut items = Items::default();
        items.visit_file(&parsed);
        let mut edits = BTreeMap::new();
        let mut additions = BTreeMap::<usize, String>::new();
        let mut decls = plan.iter().filter(|(_, d)| d.file == *file).collect::<Vec<_>>();
        decls.sort_by_key(|(_, d)| d.byte);
        for (key, decl) in decls {
            let item = items.decls.get(&decl.byte).context("missing integer default syntax")?;
            let (eq, expr) = item.default.as_ref().context("missing integer default body")?;
            let name = item.ident.to_string();
            let ty = input.get(item.ty.span().byte_range()).context("missing integer default type")?;
            ensure!(
                integer(ty)
                    && key.ends_with(&format!("::{name}"))
                    && item.generics.params.is_empty()
                    && item.generics.where_clause.is_none()
                    && item.attrs.iter().all(|a| a.path().is_ident("doc")),
                "conditional, generic or aliased integer default"
            );
            let mut refs = BTreeSet::new();
            projections(expr, &input, decl, &mut refs)?;
            ensure!(refs.iter().eq(decl.refs.keys()), "unaccounted integer projections");
            let range = expr.span().byte_range();
            let mut body = input.get(range.clone()).context("missing default expression")?.to_string();
            ensure!(!body.contains(['\n', '\r']), "multiline integer default");
            for (&start, (end, parent, field)) in decl.refs.iter().rev() {
                ensure!(range.start <= start && *end <= range.end, "projection outside default");
                body.replace_range(
                    start - range.start..*end - range.start,
                    &format!("<Self as crate{parent}>::{field}"),
                );
            }
            let start = eq.span.byte_range().start;
            let blank = input[start..range.end]
                .bytes()
                .map(|b| match b {
                    b'\n' | b'\r' => b as char,
                    _ => ' ',
                })
                .collect();
            ensure!(edits.insert(start, (range.end, blank)).is_none(), "duplicated integer default");
            let mut instances = vec![];
            let mut inherited = 0;
            for ((k, hash), v) in before {
                if k != key {
                    continue;
                }
                let imp = items.impls.get(&v.byte).context("missing integer impl syntax")?;
                ensure!(
                    imp.trait_.is_some() && imp.generics.params.is_empty() && ty == v.ty,
                    "unexpected integer implementation"
                );
                if !v.provided {
                    // Keep later line!() and tracked call sites in place.
                    let pos = imp.brace_token.span.close().byte_range().start;
                    additions.entry(pos).or_default().push_str(&format!(" const {name}: {ty} = {body}; "));
                    inherited += 1;
                }
                instances.push(json!({"implementation":hash,"byte":v.byte,"type":v.receiver,
                    "value_bits":v.bits.to_string(),"inherited":!v.provided}));
            }
            ensure!(inherited > 0, "integer default has no inheritors");
            sites.push(json!({"file":file.strip_prefix(src)?,"byte":decl.byte,"constant":key,"type":ty,
                "expression":body,"instances":instances}));
        }
        for (pos, code) in additions {
            ensure!(edits.insert(pos, (pos, code)).is_none(), "conflicting integer edits");
        }
        let mut output = input;
        let mut next = output.len();
        for (start, (end, code)) in edits.into_iter().rev() {
            ensure!(end <= next, "overlapping integer defaults");
            output.replace_range(start..end, &code);
            next = start;
        }
        syn::parse_file(&output)?;
        fs::write(file, output)?;
    }
    Ok(sites)
}

pub fn apply(src: &Path, id: &str, p: &Package, r: &Resolver<'_>, rows: &str) -> Result<Option<Value>> {
    let decls = plan(src, rows)?;
    if decls.is_empty() {
        return Ok(None);
    }
    ensure!(plan(src, &r.discover_mode(id, p, src, !p.test)?)? == decls, "different integer defaults under cfg(test)");
    let keys = decls.keys().cloned().collect::<Vec<_>>().join("\n");
    let check = |test| read(src, &r.integer_defaults(id, p, src, test, &keys)?, &decls);
    let before = [check(false)?, check(true)?];
    ensure!(inventory(&before[0]) == inventory(&before[1]), "different integer implementations under cfg(test)");
    let old = [r.forward(id, p, src, false)?, r.forward(id, p, src, true)?];
    let sites = rewrite(src, &decls, &before[0])?;
    let mut after = vec![];
    for (test, values) in [false, true].into_iter().zip(&before) {
        r.check_lints(id, p, src, test)?;
        verify(values, &check(test)?)?;
        after.push(r.forward(id, p, src, test)?);
    }
    let tracked = crate::script::check_forward_locations(&p.src, src, &old[0], Some(&old[1]), &after)?;
    Ok(Some(json!({"rule":"private integer defaults","classification":"experimental","sites":sites,
        "tracked_references":tracked,
        "verification":"Rust resolved each projection and evaluated the same integer type and bits for every implementation in library and test builds before and after translation.",
        "limit":"Arithmetic on local trait constants with concrete implementations in one module. Existing overrides are kept."})))
}

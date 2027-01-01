//! Collect *active* calls, not just the parsed methods in the file.
//! A closure's conversions have already been assigned to its enclosing
//! method by the compiler observer.
use super::super::sites;
use crate::storage::at;
use anyhow::{Context, Result, ensure};
use std::{
    collections::{BTreeMap, BTreeSet},
    path::{Path, PathBuf},
};
use syn::{ImplItem, ImplItemFn, Item, spanned::Spanned};

#[derive(Clone, PartialEq, Eq)]
pub(super) struct Projection {
    pub method: String,
    pub seal: String,
}

#[derive(Clone, Default, PartialEq, Eq)]
pub(super) struct Calls {
    pub module: String,
    pub views: BTreeMap<usize, Projection>,
    pub casts: BTreeMap<usize, String>,
    pub positions: BTreeSet<usize>,
}

pub(super) struct Getter<'a> {
    pub method: &'a ImplItemFn,
    pub location: String,
    field: String,
}

pub(super) fn getter<'a>(file: &Path, ast: &'a syn::File, n: &super::Names, role: &str) -> Option<Getter<'a>> {
    let mut found = None;
    for item in &ast.items {
        let Item::Impl(i) = item else { continue };
        if !matches!(&*i.self_ty, syn::Type::Path(t) if t.path.is_ident(&n["error"]))
            || i.trait_.is_some()
            || i.unsafety.is_some()
            || !i.generics.params.is_empty()
            || i.generics.where_clause.is_some()
            || !i.attrs.is_empty()
        {
            continue;
        }
        for method in &i.items {
            let ImplItem::Fn(f) = method else { continue };
            let [syn::Stmt::Expr(syn::Expr::Field(field), None)] = f.block.stmts.as_slice() else { continue };
            if !matches!(&field.member, syn::Member::Named(id) if id == &n[role])
                || !matches!(&*field.base, syn::Expr::Path(p) if p.path.is_ident("self"))
                || !f.attrs.iter().all(|a| a.path().is_ident("doc") || a.path().is_ident("inline"))
            {
                continue;
            }
            if found.is_some() {
                return None;
            }
            found = Some(Getter {
                method: f,
                location: sites::at(file, &f.sig.ident),
                field: format!("{}:{}", file.display(), field.span().byte_range().start),
            });
        }
    }
    found
}

#[derive(Default)]
pub(super) struct Source {
    pub validators: BTreeSet<usize>,
    pub methods: BTreeMap<usize, Calls>,
}

pub(super) fn observations(
    src: &Path,
    rows: &str,
    validate: &str,
    getter: &Getter<'_>,
) -> Result<BTreeMap<PathBuf, Source>> {
    let mut files = BTreeMap::<PathBuf, Source>::new();
    let head = format!("use\t{validate}\t");
    for row in rows.lines().filter_map(|r| r.strip_prefix(&head)) {
        let (site, _) = row.split_once('\t').context("missing validator path")?;
        let (file, pos) = at(src, site)?;
        files.entry(file).or_default().validators.insert(pos);
    }
    for row in rows.lines().filter_map(|r| r.strip_prefix("byte_conversion\t")) {
        let fields = row.split('\t').collect::<Vec<_>>();
        let [kind, module, owner, site, def, method, context, hidden] = fields.as_slice() else {
            anyhow::bail!("invalid conversion record")
        };
        let (path, id) = at(src, owner)?;
        let Some(file) = files.get_mut(&path) else { continue };
        let (local, position) = at(src, site)?;
        ensure!(local == path, "conversion outside method");
        let calls = file.methods.entry(id).or_insert_with(|| Calls { module: (*module).into(), ..Calls::default() });
        ensure!(calls.module == *module, "inconsistent conversion module");
        let fresh = match *kind {
            "identity" if *def != "-" && !context.is_empty() => {
                calls.views.insert(position, Projection { method: (*method).into(), seal: (*context).into() }).is_none()
            }
            "cast" if *def == "-" && *context == "core" => calls.casts.insert(position, (*hidden).into()).is_none(),
            "position" if *def == getter.location => calls.positions.insert(position),
            "position" => continue,
            _ => anyhow::bail!("unknown byte conversion"),
        };
        ensure!(fresh, "ambiguous conversion call");
    }
    files.retain(|_, f| f.methods.values().any(|c| !c.casts.is_empty()));
    Ok(files)
}

impl Getter<'_> {
    // The accessor must belong to the error of this validator in both
    // builds, including after the method has moved to the child module.
    pub fn matches(&self, rows: &str, validator: &str, kind: &str) -> bool {
        let calls = format!("byte_validator\t{validator}\t");
        let Some(error) = rows.lines().find_map(|line| line.strip_prefix(&calls)?.split('\t').nth(1)) else {
            return false;
        };
        let key = format!("byte_error_field\t{kind}\t{}\t{}\t{error}", self.location, self.field);
        rows.lines().filter(|line| *line == key).count() == 1
    }

    pub fn source(&self, text: &str, field: &str, ty: &str) -> Result<Option<super::Accessor>> {
        let f = self.method;
        let name = f.sig.ident.to_string();
        let start = f.span().byte_range().start;
        if !super::same(
            &text[f.vis.span().byte_range().start..f.span().byte_range().end],
            &format!("pub fn {name}(&self) -> {ty} {{ self.{field} }}"),
        )? {
            return Ok(None);
        }
        Ok(Some(super::Accessor {
            name,
            rust: text[f.span().byte_range()].to_owned(),
            insertion: f.block.brace_token.span.open().byte_range().start - start,
        }))
    }
}

impl Calls {
    pub fn at_offsets(&self, f: impl Fn(usize) -> usize) -> Self {
        Self {
            module: self.module.clone(),
            views: self.views.iter().map(|(p, id)| (f(*p), id.clone())).collect(),
            casts: self.casts.iter().map(|(p, h)| (f(*p), h.clone())).collect(),
            positions: self.positions.iter().map(|p| f(*p)).collect(),
        }
    }
}

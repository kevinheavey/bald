//! Rust derives Debug for C function pointers by displaying their address.
//! Rattle's FnPtr excludes extern functions. Keep the callback types and
//! their calling convention intact, converting only the formatting argument.
use crate::{graph::Package, resolve::Resolver, storage::at, test_scope::TestScope};
use anyhow::{Context, Result, bail, ensure};
use serde_json::{Value, json};
use std::{
    collections::BTreeMap,
    fmt::Write,
    fs,
    ops::Range,
    path::{Path, PathBuf},
};
use syn::{spanned::Spanned, visit::Visit};

#[cfg(test)]
mod enum_tests;
pub(crate) mod enums;
#[cfg(test)]
mod tests;

pub fn candidate(rows: &str) -> bool {
    rows.lines().any(|r| r.starts_with("callback_debug\t"))
}

#[derive(Debug, PartialEq, Eq)]
struct Site {
    owner: String,
    derive: usize,
    fields: Vec<(String, bool, String)>,
}
type Plan = BTreeMap<PathBuf, BTreeMap<usize, Site>>;

fn plan(src: &Path, rows: &str) -> Result<Plan> {
    let mut sites = Plan::new();
    for row in rows.lines().filter(|r| r.starts_with("callback_debug\t")) {
        let parts = row.split('\t').collect::<Vec<_>>();
        let [_, pos, call, owner, fields @ ..] = parts.as_slice() else { bail!("invalid callback Debug evidence") };
        let (path, start) = at(src, pos)?;
        let (file, derive) = at(src, call)?;
        ensure!(path == file && derive < start, "indirect callback Debug derive");
        let fields = fields
            .iter()
            .map(|field| {
                let mut parts = field.splitn(3, ':');
                let name = parts.next().context("missing field")?;
                let pointer = parts.next().context("missing callback selection")?.parse::<bool>()?;
                let ty = parts.next().context("missing callback field type")?;
                Ok((name.to_owned(), pointer, ty.to_owned()))
            })
            .collect::<Result<Vec<_>>>()?;
        ensure!(fields.iter().any(|(_, callback, _)| *callback), "missing callback field");
        let site = Site { owner: (*owner).into(), derive, fields };
        ensure!(sites.entry(path).or_default().insert(start, site).is_none(), "ambiguous callback Debug derive");
    }
    Ok(sites)
}

#[derive(Default)]
struct Items<'a>(BTreeMap<usize, &'a syn::ItemStruct>);

impl<'a> Visit<'a> for Items<'a> {
    fn visit_item_struct(&mut self, item: &'a syn::ItemStruct) {
        self.0.insert(item.ident.span().byte_range().start, item);
    }
}

fn rewrite(text: &str, item: &syn::ItemStruct, site: &Site, changes: &mut Vec<(Range<usize>, String)>) -> Result<()> {
    let name = &item.ident;
    let syn::Fields::Named(fields) = &item.fields else { bail!("expected named callback fields") };
    ensure!(
        item.generics.params.is_empty()
            && item.generics.where_clause.is_none()
            && fields.named.len() == site.fields.len()
            && site.owner.rsplit("::").next().is_some_and(|n| name == n)
            && !name.to_string().starts_with("r#"),
        "callback record differs from compiler inventory"
    );
    let mut guard = String::new();
    let mut removed = false;
    for a in &item.attrs {
        if a.path().is_ident("cfg") {
            guard.push_str(text.get(a.span().byte_range()).context("missing callback guard")?);
        } else if a.path().is_ident("derive") {
            let ids = a.parse_args_with(syn::punctuated::Punctuated::<syn::Ident, syn::Token![,]>::parse_terminated)?;
            let mut keep = Vec::new();
            let mut edit = false;
            for id in ids {
                if id == "Debug" {
                    ensure!(!removed && id.span().byte_range().start == site.derive, "unexpected Debug derive");
                    removed = true;
                    edit = true;
                } else {
                    ensure!(
                        matches!(id.to_string().as_str(), "Copy" | "Clone" | "Default"),
                        "unreviewed callback derive"
                    );
                    keep.push(id.to_string());
                }
            }
            if edit {
                let output = if keep.is_empty() { String::new() } else { format!("#[derive({})]", keep.join(",")) };
                changes.push((a.span().byte_range(), output));
            }
        } else {
            ensure!(
                a.path().is_ident("doc")
                    || a.path().is_ident("allow")
                    || (a.path().is_ident("repr") && a.parse_args::<syn::Ident>()? == "C"),
                "unsupported callback attribute"
            );
        }
    }
    ensure!(removed, "callback Debug derive not explicit");
    let mut output = format!(
        r#"
{guard}
#[automatically_derived]
impl ::core::fmt::Debug for {name} {{
    fn fmt(&self, fmt: &mut ::core::fmt::Formatter<'_>) -> ::core::fmt::Result {{
        fmt.debug_struct("{name}")"#
    );
    for (f, (label, pointer, _)) in fields.named.iter().zip(&site.fields) {
        ensure!(
            f.ident.as_ref().is_some_and(|id| id == label)
                && !label.starts_with("r#")
                && f.attrs.iter().all(|a| a.path().is_ident("doc")),
            "unexpected callback field {name}.{label}"
        );
        let mut value = format!("self.{label}");
        if *pointer {
            // Both inputs and the unmodified callback field keep their
            // extern "C" signature. No pointer is invoked or dereferenced.
            value.push_str(".map(|address| unsafe { ::core::mem::transmute::<_, *const ()>(address) })");
        }
        write!(output, "\n            .field(\"{label}\", &{value})")?;
    }
    output.push_str("\n            .finish()\n    }\n}");
    let end = fields.brace_token.span.close().byte_range().end;
    changes.push((end..end, output));
    Ok(())
}

pub fn apply(src: &Path, id: &str, p: &Package, r: &Resolver<'_>, discovered: &str) -> Result<Value> {
    let sites = plan(src, discovered)?;
    let other = !p.test;
    let (alternate, _) = TestScope::inspect(id, p, r, || r.discover_mode(id, p, src, other))?;
    let alternate = alternate.context("callback Debug requires both library and test metadata")?;
    ensure!(!sites.is_empty() && plan(src, &alternate)? == sites, "callback Debug differs under cfg(test)");
    let mut inventory = Vec::new();
    for (path, records) in sites {
        let mut text = fs::read_to_string(&path)?;
        let mut changes = Vec::new();
        let syntax = syn::parse_file(&text)?;
        let mut items = Items::default();
        items.visit_file(&syntax);
        for (pos, site) in records {
            let item = items.0.get(&pos).context("callback record must be explicit")?;
            rewrite(&text, item, &site, &mut changes)?;
            let pointers =
                site.fields.iter().filter(|(_, cb, _)| *cb).map(|(n, _, ty)| (n, ty)).collect::<BTreeMap<_, _>>();
            inventory.push(json!({"record":site.owner,"fields":pointers,"file":path.strip_prefix(src)?}));
        }
        changes.sort_by_key(|(range, _)| range.start);
        let mut limit = text.len();
        for (range, new) in changes.into_iter().rev() {
            ensure!(range.end <= limit && text.get(range.clone()).is_some(), "invalid callback edit");
            limit = range.start;
            text.replace_range(range, &new);
        }
        fs::write(path, text)?;
    }
    for test in [false, true] {
        ensure!(!candidate(&r.discover_mode(id, p, src, test)?), "untranslated callback derive");
        r.check_lints(id, p, src, test)?;
    }
    Ok(json!({"rule":"Debug for optional C function pointers","classification":"experimental","records":inventory,
        "verification":"rustc-resolved builtin Debug and Option, field order, types and post-rewrite checks in library and test configurations",
        "limit":"x86-64 Linux only. Casts a present function pointer to a data pointer solely for address formatting."}))
}

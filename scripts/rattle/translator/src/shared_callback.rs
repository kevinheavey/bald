//! Preserve erased shared callback storage without inventing a live
//! static reference. A MaybeUninit holds the bits of the original borrow.
//! Only a direct unsafe invocation materializes a short-lived reference.
use crate::{graph::Package, resolve::Resolver, storage::at};
use anyhow::{Context, Result, bail, ensure};
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Path, PathBuf},
};
use syn::{Expr, Type, spanned::Spanned};

#[cfg(test)]
mod tests;

#[derive(Clone, Debug, Eq, PartialEq)]
struct Site {
    end: usize,
    key: String,
    kind: String,
    detail: String,
}
type Plan = BTreeMap<PathBuf, BTreeMap<usize, Site>>;

pub(crate) fn candidate(rows: &str) -> bool {
    rows.lines().any(|s| s.starts_with("shared_callback\traw\t"))
}
fn plan(src: &Path, rows: &str, after: Option<&BTreeSet<String>>) -> Result<Plan> {
    let mut result = Plan::new();
    for line in rows.lines().filter(|s| s.starts_with("shared_callback\t")) {
        let fields = line.split('\t').collect::<Vec<_>>();
        let ["shared_callback", mode, key, kind, lo, hi, detail] = fields.as_slice() else {
            bail!("invalid shared callback evidence")
        };
        if *mode == "slot" && after.is_none_or(|names| !names.contains(*key)) {
            continue;
        }
        ensure!(*mode == if after.is_some() { "slot" } else { "raw" }, "unexpected callback representation for {key}");
        if *kind == "blocked" {
            bail!("unsupported shared callback {key}: {detail}");
        }
        ensure!(matches!(*kind, "field" | "store" | "call"), "unknown callback operation");
        let (file, start) = at(src, lo)?;
        let (other, end) = at(src, hi)?;
        let item = Site { end, key: key.to_string(), kind: kind.to_string(), detail: detail.to_string() };
        ensure!(
            file == other && start < end && result.entry(file).or_default().insert(start, item).is_none(),
            "ambiguous callback storage site"
        );
    }
    Ok(result)
}

fn object(raw: &str) -> Result<&str> {
    let Type::Ptr(ptr) = syn::parse_str(raw)? else { bail!("expected a raw shared callback type") };
    let Type::Paren(paren) = *ptr.elem else { bail!("expected an explicit callback type") };
    let range = paren.span().byte_range();
    let Type::TraitObject(obj) = *paren.elem else { bail!("expected a callback trait object") };
    ensure!(
        ptr.const_token.is_some()
            && obj.dyn_token.is_some()
            && obj.bounds.iter().all(|b| matches!(b, syn::TypeParamBound::Trait(_))),
        "unexpected shared callback bounds"
    );
    let result = raw.get(range).context("missing callback type")?;
    let _: Type = syn::parse_str(result)?;
    Ok(result)
}
fn invoke(text: &str, key: &str, object: &str) -> Result<String> {
    let mut expr = syn::parse_str::<Expr>(text)?;
    while let Expr::Paren(p) = expr {
        ensure!(p.attrs.is_empty(), "attributed callback invocation");
        expr = *p.expr;
    }
    let Expr::Unary(deref) = expr else { bail!("expected callback dereference") };
    let Expr::Field(field) = *deref.expr else { bail!("expected direct callback field") };
    let Expr::Path(base) = *field.base else { bail!("expected callback parameter") };
    let syn::Member::Named(name) = field.member else { bail!("expected named callback field") };
    let receiver = base.path.get_ident().context("expected simple callback receiver")?;
    ensure!(
        base.qself.is_none()
            && base.attrs.is_empty()
            && deref.attrs.is_empty()
            && field.attrs.is_empty()
            && matches!(deref.op, syn::UnOp::Deref(_))
            && key.rsplit_once('.').is_some_and(|(_, n)| name == n),
        "unexpected callback load"
    );
    Ok(format!("(::core::mem::transmute::<_, &{object}>({receiver}.{name}))"))
}

fn rewrite(src: &Path, initial: &Plan) -> Result<(Plan, BTreeSet<String>, Vec<Value>)> {
    let mut types = BTreeMap::new();
    let mut keys = BTreeSet::new();
    let mut stores = BTreeSet::new();
    let mut calls = BTreeSet::new();
    for (file, sites) in initial {
        let text = fs::read_to_string(file)?;
        for (&start, site) in sites {
            let key = site.key.clone();
            match site.kind.as_str() {
                "field" => {
                    let ty = object(text.get(start..site.end).context("invalid callback declaration")?)?;
                    ensure!(types.insert(key.clone(), ty.to_owned()).is_none(), "duplicate callback field");
                    keys.insert(key);
                }
                "store" => {
                    stores.insert(key);
                }
                "call" => {
                    calls.insert(key);
                }
                _ => bail!("invalid shared callback edit"),
            }
        }
    }
    ensure!(!keys.is_empty() && keys == stores && keys == calls, "incomplete shared callback uses");
    let mut expected = Plan::new();
    let mut inventory = vec![];
    for (file, sites) in initial {
        let before = fs::read_to_string(file)?;
        let mut code = String::new();
        let mut prev = 0;
        for (&start, site) in sites {
            code.push_str(before.get(prev..start).context("overlapping shared callback edits")?);
            let raw = before.get(start..site.end).context("invalid shared callback span")?;
            let replacement = if site.kind == "call" {
                invoke(raw, &site.key, &types[&site.key])?
            } else {
                let obj = object(raw)?;
                format!("::core::mem::MaybeUninit<&'static {obj}>")
            };
            let i = code.len();
            code.push_str(&replacement);
            expected.entry(file.clone()).or_default().insert(i, Site { end: code.len(), ..site.clone() });
            inventory.push(json!({"file":file.strip_prefix(src)?,"byte":start,"field":site.key,
                "operation":site.kind,"resolved":site.detail,"before":raw,"after":replacement}));
            prev = site.end;
        }
        code.push_str(&before[prev..]);
        syn::parse_file(&code)?;
        fs::write(file, code)?;
    }
    Ok((expected, keys, inventory))
}

pub(crate) fn apply(src: &Path, id: &str, p: &Package, r: &Resolver<'_>, rows: &str) -> Result<Value> {
    ensure!(p.edition != "2015", "shared callback storage needs absolute core paths");
    let original = plan(src, rows, None)?;
    let alternate = plan(src, &r.discover_mode(id, p, src, !p.test)?, None)?;
    ensure!(original == alternate, "shared callback sites differ under cfg(test)");
    let (expected, keys, sites) = rewrite(src, &original)?;
    for test in [false, true] {
        r.check_lints(id, p, src, test)?;
        let actual = plan(src, &r.discover_mode(id, p, src, test)?, Some(&keys))?;
        ensure!(actual == expected, "shared callback layout, signature or use changed in test={test}");
    }
    Ok(json!({"rule":"shared callback storage","classification":"experimental","sites":sites,
        "verification":"Checked private records with explicit Send and Sync. Rust field offsets, sizes and alignment, original reference arguments and direct Fn calls agree after editing in the library and tests.",
        "requires_review":true,"limit":"The original caller must keep the shared callback live through the last call. Worker synchronization and the unsafe lifetime erasure remain unproved. Rattle aborts on panic even inside catch_unwind."}))
}

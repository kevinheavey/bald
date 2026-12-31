//! Private cyclic ownership in the Rust dialect. Keep the callback and
//! all allocation users intact. The helper has a separate safety boundary.
use crate::{graph::Package, projection::Executable, reports::digest_bytes, resolve::Resolver, storage::at};
use anyhow::{Context, Result, bail, ensure};
use serde_json::{Value, json};
use std::{
    collections::BTreeMap,
    fs,
    path::{Path, PathBuf},
};
use syn::{Expr, GenericArgument, Pat, PathArguments, Type, Visibility, spanned::Spanned, visit::Visit};

#[cfg(test)]
mod tests;

const HELPER: &str = include_str!("cyclic/owner.rs.in");
const RULE: &str = "private cyclic ownership";
const OWNER: &str = "__BaldCyclicOwner";
const OBSERVER: &str = "__BaldCyclicObserver";

pub(super) fn candidate(rows: &str) -> bool {
    rows.lines().any(|row| row.starts_with("cyclic_call\tnew_cyclic\t") || row.starts_with("cyclic_block\t"))
}

#[derive(Debug, Eq, PartialEq)]
struct Plan {
    file: PathBuf,
    payload: String,
    declaration: usize,
    fields: BTreeMap<usize, String>,
    calls: BTreeMap<usize, (usize, String)>,
}

fn plan(src: &Path, rows: &str) -> Result<Plan> {
    let rows = rows
        .lines()
        .filter(|s| s.starts_with("cyclic_"))
        .map(|s| s.split('\t').collect::<Vec<_>>())
        .collect::<Vec<_>>();
    let mut roots = rows.iter().filter(|r| r.get(1) == Some(&"new_cyclic"));
    let ["cyclic_call", "new_cyclic", _, _, decl, payload, identity] =
        roots.next().context("expected a private cyclic payload")?.as_slice()
    else {
        bail!("invalid cyclic constructor")
    };
    ensure!(roots.next().is_none(), "multiple cyclic constructors");
    let (file, declaration) = at(src, decl).context("expanded cyclic payload")?;
    let offset = |site: &str| -> Result<usize> {
        let (f, n) = at(src, site).context("expanded cyclic site")?;
        ensure!(file == f, "cyclic handles span several files");
        Ok(n)
    };
    let mut fields = BTreeMap::new();
    let mut calls = BTreeMap::new();
    for row in &rows {
        match row.as_slice() {
            ["cyclic_field", site, kind @ ("Arc" | "Weak")] => {
                ensure!(fields.insert(offset(site)?, kind.to_string()).is_none(), "ambiguous cyclic field")
            }
            ["cyclic_call", method @ ("new_cyclic" | "downgrade"), lo, hi, d, p, h] if h == identity => {
                let start = offset(lo)?;
                let end = offset(hi)?;
                ensure!(
                    d == decl
                        && p == payload
                        && end > start
                        && calls.insert(start, (end, method.to_string())).is_none(),
                    "inconsistent cyclic call"
                )
            }
            ["cyclic_call", "downgrade", ..] => (),
            _ => bail!("unsupported cyclic ownership inventory"),
        }
    }
    Ok(Plan { file, payload: payload.to_string(), declaration, fields, calls })
}

fn handle(ty: &Type, kind: &str, payload: &str) -> Result<usize> {
    let Type::Path(p) = ty else { bail!("expected a named cyclic handle") };
    ensure!(
        p.qself.is_none() && p.path.leading_colon.is_none() && p.path.segments.len() == 1,
        "expected unqualified cyclic handle"
    );
    let seg = &p.path.segments[0];
    let PathArguments::AngleBracketed(args) = &seg.arguments else { bail!("missing cyclic payload") };
    ensure!(
        seg.ident == kind
            && args.args.len() == 1
            && matches!(&args.args[0], GenericArgument::Type(Type::Path(t)) if t.qself.is_none() && t.path.is_ident(payload)),
        "indirect cyclic handle"
    );
    Ok(seg.ident.span().byte_range().start)
}

#[derive(Default)]
struct Calls<'a>(BTreeMap<usize, Vec<&'a syn::ExprCall>>);
impl<'a> Visit<'a> for Calls<'a> {
    fn visit_expr_call(&mut self, call: &'a syn::ExprCall) {
        self.0.entry(call.func.span().byte_range().start).or_default().push(call);
        syn::visit::visit_expr_call(self, call)
    }
}

type Replacements = BTreeMap<usize, (&'static str, &'static str)>;
impl Plan {
    fn replacements(&self, syntax: &syn::File) -> Result<Replacements> {
        let mut edits = Replacements::new();
        let mut remaining = self.fields.clone();
        let mut found = false;
        for node in &syntax.items {
            let syn::Item::Struct(item) = node else { continue };
            if item.ident.span().byte_range().start == self.declaration {
                ensure!(
                    !found
                        && item.ident == self.payload
                        && item.generics.params.is_empty()
                        && matches!(item.vis, Visibility::Inherited),
                    "cyclic payload must be private and monomorphic"
                );
                found = true;
            }
            for field in &item.fields {
                let Some(name) = &field.ident else { continue };
                let Some(kind) = remaining.remove(&name.span().byte_range().start) else { continue };
                ensure!(
                    matches!(field.vis, Visibility::Inherited)
                        && item.attrs.iter().all(|a| a.path().is_ident("doc"))
                        && field.attrs.iter().all(|a| a.path().is_ident("doc")),
                    "expected ordinary private cyclic field"
                );
                let start = handle(&field.ty, &kind, &self.payload)?;
                let pair = if kind == "Arc" { ("Arc", OWNER) } else { ("Weak", OBSERVER) };
                ensure!(edits.insert(start, pair).is_none(), "overlapping cyclic field");
            }
        }
        ensure!(found && remaining.is_empty(), "missing cyclic declaration or field");
        let mut calls = Calls::default();
        calls.visit_file(syntax);
        for (&start, (end, method)) in &self.calls {
            let [call] = calls.0.get(&start).context("cyclic call must be direct")?.as_slice() else {
                bail!("repeated cyclic call")
            };
            let Expr::Path(path) = &*call.func else { bail!("expected an associated cyclic function") };
            ensure!(
                path.span().byte_range() == (start..*end)
                    && path.qself.is_none()
                    && path.path.leading_colon.is_none()
                    && path.path.segments.len() == 2
                    && path.path.segments[0].ident == "Arc"
                    && path.path.segments[1].ident == method.as_str()
                    && path.path.segments.iter().all(|s| s.arguments.is_none())
                    && call.args.len() == 1
                    && edits.insert(start, ("Arc", OWNER)).is_none(),
                "expected a direct standard Arc operation"
            );
            if method == "new_cyclic" {
                let Expr::Closure(f) = &call.args[0] else { bail!("expected an explicit cyclic builder") };
                ensure!(f.inputs.len() == 1, "expected one cyclic builder parameter");
                let Pat::Type(arg) = &f.inputs[0] else { bail!("expected a typed weak parameter") };
                let Type::Reference(weak) = &*arg.ty else { bail!("expected a borrowed weak parameter") };
                let start = handle(&weak.elem, "Weak", &self.payload)?;
                ensure!(
                    weak.mutability.is_none() && edits.insert(start, ("Weak", OBSERVER)).is_none(),
                    "invalid weak parameter"
                );
            }
        }
        Ok(edits)
    }
}

pub(super) fn apply(src: &Path, id: &str, p: &Package, r: &Resolver<'_>, rows: &str) -> Result<Value> {
    ensure!(p.edition != "2015", "cyclic handles require the extern prelude");
    let sites = plan(src, rows)?;
    let peer = plan(src, &r.discover_mode(id, p, src, !p.test)?)?;
    ensure!(sites == peer, "cyclic ownership differs between library and test builds");
    let mut text = fs::read_to_string(&sites.file)?;
    ensure!(![OWNER, OBSERVER, "__bald_cycle"].iter().any(|k| text.contains(k)), "cyclic helper name collision");
    let replacements = sites.replacements(&syn::parse_file(&text)?)?;
    let bodies =
        |kind: &str| Executable::collect(|test, remap| r.body_fingerprints(id, p, src, test, remap, (0, kind)));
    let before = bodies("--bald-fingerprint")?;
    let mut edits = Vec::new();
    let mut limit = text.len();
    for (at, (old, new)) in replacements.into_iter().rev() {
        let end = at + old.len();
        ensure!(end <= limit && text.get(at..end) == Some(old), "changed cyclic source");
        text.replace_range(at..end, new);
        limit = at;
        edits.push(json!({"byte":at,"before":old,"after":new}));
    }
    text.push('\n');
    text.push_str(HELPER);
    syn::parse_file(&text)?;
    fs::write(&sites.file, &text)?;
    for test in [false, true] {
        r.check_lints(id, p, src, test)?;
        ensure!(!candidate(&r.discover_mode(id, p, src, test)?), "unresolved cyclic construction");
    }
    before.verify(&bodies("--bald-cyclic")?,src,p,RULE,json!({
        "rule":RULE,"classification":"compatibility","requires_review":true,
        "file":sites.file.strip_prefix(src)?,"payload":sites.payload,"sites":edits,"helper_sha256":digest_bytes(HELPER.as_bytes()),
        "verification":"Compared caller MIR in both Rust configurations after mapping the two private handles and three inherent operations back to Arc and Weak. Checked pointer and Option layouts.",
        "limit":"One allocation with two atomic counts. The unsafe lifetime protocol, ordering and destructor require separate review. Rattle aborts on panic."
    }))
}

pub(super) fn check_helper(src: &Path, changes: &[Value]) -> Result<()> {
    let mut matches = changes.iter().filter(|m| m["rule"] == RULE);
    let edit = matches.next().context("missing cyclic helper evidence")?;
    let file = src.join(edit["file"].as_str().context("missing cyclic source")?);
    ensure!(
        matches.next().is_none()
            && edit["helper_sha256"] == digest_bytes(HELPER.as_bytes())
            && fs::read_to_string(file)?.matches(HELPER).count() == 1,
        "cyclic helper changed during generation"
    );
    Ok(())
}

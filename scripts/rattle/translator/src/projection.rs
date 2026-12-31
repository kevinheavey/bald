//! Give an associated type default its own witness when resolving the
//! original bound would make the default refer to itself. Keep that
//! equality on the public item. Do not add fields, calls or value types.
use crate::{graph::Package, reports::digest_bytes, resolve::Resolver, storage::at, test_scope::TestScope};
use anyhow::{Context, Result, bail, ensure};
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Path, PathBuf},
};
use syn::{Generics, Type, spanned::Spanned};

pub(crate) mod cycle;
mod equality;
#[cfg(test)]
mod tests;

const PREFIX: &str = "__bald_assoc_";

#[derive(PartialEq, Eq, PartialOrd, Ord)]
struct Site {
    file: PathBuf,
    default: usize,
    input: usize,
    identity: String,
    param: String,
    receiver: String,
    item: String,
    source: String,
    role: String,
}

type Plan = BTreeMap<Site, String>;

pub fn candidate(rows: &str) -> bool {
    rows.lines().any(|row| row.starts_with("bound_default\tdirect\t"))
}

fn plan(src: &Path, rows: &str) -> Result<Plan> {
    let mut out = Plan::new();
    let mut locations = BTreeSet::new();
    for row in rows.lines().filter(|r| r.starts_with("bound_default\t")) {
        let columns = row.split('\t').collect::<Vec<_>>();
        let [_, via, role, pos, base, owner, output, param, index, receiver, source, item] = columns.as_slice() else {
            bail!("incomplete associated default evidence")
        };
        ensure!(
            matches!((*via, *role), ("direct", "signature" | "field" | "separate") | (_, "rewritten")),
            "unknown associated default role"
        );
        let (file, default) = at(src, pos).context("expanded associated default")?;
        let (same, input) = at(src, base).context("expanded projection receiver")?;
        ensure!(
            same == file && input < default && index.parse::<usize>()? < output.parse::<usize>()?,
            "invalid associated default positions"
        );
        ensure!(locations.insert((file.clone(), default)), "ambiguous associated default");
        let identity = format!("{owner}#{output}={source}({index})");
        let site = Site {
            file,
            default,
            input,
            identity,
            param: param.to_string(),
            receiver: receiver.to_string(),
            item: item.to_string(),
            source: source.to_string(),
            role: role.to_string(),
        };
        out.insert(site, via.to_string());
    }
    Ok(out)
}

// Only generics in this file's own module can use a helper appended
// here. A helper inside a private module keeps the trait out of glob
// imports while a public member lets external callers use the default.
fn generics(item: &syn::Item) -> Option<&Generics> {
    match item {
        syn::Item::Struct(t) => Some(&t.generics),
        syn::Item::Enum(t) => Some(&t.generics),
        syn::Item::Trait(t) => Some(&t.generics),
        _ => None,
    }
}

fn fragment(
    text: &str,
    syntax: &syn::File,
    site: &Site,
    module: &str,
) -> Result<(usize, std::ops::Range<usize>, String, String)> {
    let start = |p: &syn::TypeParam| p.ident.span().byte_range().start;
    let params = syntax
        .items
        .iter()
        .filter_map(generics)
        .find(|g| g.type_params().any(|p| start(p) == site.default))
        .context("expected a module-level associated type default")?;
    let output = params.type_params().find(|p| start(p) == site.default).context("missing default parameter")?;
    let input = params.type_params().find(|p| start(p) == site.input).context("missing earlier type parameter")?;
    ensure!(
        input.ident == site.receiver
            && output.ident == site.param
            && input.default.is_none()
            && input.bounds.is_empty()
            && input.colon_token.is_none()
            && input.attrs.is_empty()
            && output.attrs.is_empty(),
        "expected a plain earlier type parameter for the projection"
    );
    let Some(Type::Path(ty)) = &output.default else { bail!("expected an associated type path") };
    let q = ty.qself.as_ref().context("expected an explicit projection")?;
    let mut segments = ty.path.segments.iter();
    let tr = segments.next().context("missing projected trait")?;
    let item = segments.next().context("missing associated type")?;
    ensure!(
        segments.next().is_none()
            && q.position == 1
            && q.as_token.is_some()
            && ty.path.leading_colon.is_none()
            && matches!(tr.arguments, syn::PathArguments::None)
            && matches!(item.arguments, syn::PathArguments::None)
            && matches!(q.ty.as_ref(), Type::Path(path) if path.qself.is_none() && path.path.is_ident(&input.ident))
            && item.ident == site.item,
        "expected a simple qualified associated type"
    );
    let span = ty.span().byte_range();
    let old = &text[span.clone()];
    ensure!(
        !old.contains(['\n', '\r']) && !old.contains("//") && !old.contains("/*"),
        "multiline or commented associated type default"
    );
    let (t, a, r) = (&tr.ident, &item.ident, &input.ident);
    if module == equality::MODULE {
        let (span, body) = equality::predicate(text, params, site, t, old)?;
        return Ok((input.ident.span().byte_range().end, span, body, String::new()));
    }
    let helper = format!(
        "\nmod {module} {{ pub trait Projection {{type Target;}} impl<T: super::{t}> Projection for T {{type Target=<T as super::{t}>::{a};}} }}\n"
    );
    let body = format!("<{r} as {module}::Projection>::Target");
    Ok((input.ident.span().byte_range().end, span, body, helper))
}

fn rewrite(src: &Path, plan: &Plan) -> Result<(BTreeMap<String, String>, Vec<Value>)> {
    let mut expected = BTreeMap::new();
    let mut edits = vec![];
    let sources = equality::signature_sources(plan);
    if !sources.is_empty() {
        let root = fs::read_to_string(src.join("lib.rs")).context("shared default requires a library root")?;
        ensure!(!root.contains(equality::MODULE), "associated equality helper collision");
    }
    let files = plan.keys().map(|s| &s.file).collect::<BTreeSet<_>>();
    for file in files {
        let mut text = fs::read_to_string(file)?;
        ensure!(!text.contains(PREFIX), "associated default helper collision");
        let syntax = syn::parse_file(&text)?;
        let mut replacements = vec![];
        let mut helpers = String::new();
        let mut inputs = BTreeSet::new();
        for (i, site) in plan.keys().filter(|s| s.file == *file).enumerate() {
            let shared = equality::linked(site, &sources);
            let module = if shared { equality::MODULE.to_owned() } else { format!("{PREFIX}{i}") };
            let (at, span, body, helper) = fragment(&text, &syntax, site, &module)?;
            ensure!(inputs.insert(at), "multiple projections from one parameter");
            ensure!(expected.insert(site.identity.clone(), module.clone()).is_none(), "duplicate default identity");
            edits.push(json!({"file":file.strip_prefix(src)?,"byte":site.default,"definition":site.identity,"edit_byte":span.start,"shared_equality":shared,"original":&text[span.clone()],"replacement":body}));
            helpers.push_str(&helper);
            if !shared {
                replacements.push((at..at, format!(": {module}::Projection")));
            }
            replacements.push((span, body));
        }
        replacements.sort_by_key(|edit| edit.0.start);
        let mut stop = text.len();
        for (span, replacement) in replacements.into_iter().rev() {
            ensure!(span.end <= stop, "overlapping projection sites");
            stop = span.start;
            text.replace_range(span, &replacement);
        }
        text.push_str(&helpers);
        syn::parse_file(&text)?;
        fs::write(file, text)?;
    }
    if !sources.is_empty() {
        equality::append(src)?;
    }
    Ok((expected, edits))
}

/// Only the fresh nodes introduced by the recorded sites can shift a
/// later lint root. Pass these positions to the private rustc adapter
/// in each configuration, including for nested closure bodies.
pub(crate) fn inserted<'a>(mode: &str, sites: impl IntoIterator<Item = (&'a PathBuf, usize)>) -> Result<String> {
    use std::fmt::Write;
    let mut arg = format!("{mode}=");
    for (file, start) in sites {
        let path = file.to_str().context("non-UTF-8 insertion path")?;
        ensure!(!path.contains(['\n', '\r']), "line break in insertion path");
        writeln!(arg, "{path}:{start}")?;
    }
    Ok(arg)
}

pub(crate) fn fingerprints(rows: &str) -> Result<BTreeMap<(&str, &str), &str>> {
    let (_, body) = rows.split_once("locations-complete\n").context("incomplete tracked calls")?;
    let mut out = BTreeMap::new();
    let lines = body.strip_suffix("mir-complete\n").context("incomplete typed MIR")?;
    for row in lines.lines() {
        let cols = row.split('\t').collect::<Vec<_>>();
        let ["mir", key, kind, value] = cols.as_slice() else { bail!("invalid typed MIR record") };
        ensure!(!value.is_empty() && out.insert((*key, *kind), *value).is_none(), "duplicate typed MIR record");
    }
    Ok(out)
}

fn verified<'a>(before: &'a str, after: &str) -> Result<BTreeMap<(&'a str, &'a str), &'a str>> {
    let a = fingerprints(before)?;
    let b = fingerprints(after)?;
    ensure!(a == b, "retained typed MIR changed");
    Ok(a)
}

pub(crate) fn comparison(before: &str, after: &str, report_before: &str, report_after: &str) -> Result<Value> {
    let exact = verified(before, after)?;
    let stable = verified(report_before, report_after).context("checking path-remapped MIR")?;
    ensure!(exact.keys().eq(stable.keys()), "path remapping changed the typed MIR inventory");
    let remapped = exact.values().zip(stable.values()).filter(|(a, b)| a != b).count();
    let mut bytes = String::new();
    for ((name, kind), fp) in &stable {
        bytes.push_str(&format!("{name}\t{kind}\t{fp}\n"));
    }
    Ok(json!({"records":stable.len(),"remapped_records":remapped,"sha256":digest_bytes(bytes.as_bytes())}))
}

// Compare the real staged paths, then repeat with a reproducible root
// for the published hashes. Keep the library and test inventories separate.
pub(crate) struct Executable {
    actual: [String; 2],
    stable: [String; 2],
}

impl Executable {
    pub fn collect(mut read: impl FnMut(bool, bool) -> Result<String>) -> Result<Self> {
        Ok(Self { actual: [read(false, false)?, read(true, false)?], stable: [read(false, true)?, read(true, true)?] })
    }

    pub fn verify(&self, after: &Self, src: &Path, p: &Package, rule: &str, mut report: Value) -> Result<Value> {
        let (tracked, unread) = crate::script::check_read_locations(&p.src, src, &self.actual, &after.actual)?;
        let mut comparisons = vec![];
        for i in 0..2 {
            comparisons.push(
                comparison(&self.actual[i], &after.actual[i], &self.stable[i], &after.stable[i])
                    .with_context(|| format!("{rule} changed executable MIR (test={})", i == 1))?,
            );
        }
        report["tracked_references"] = json!(tracked);
        report["unread_sources"] = json!(unread);
        report["comparisons"] = json!(comparisons);
        Ok(report)
    }
}

pub fn apply(src: &Path, id: &str, p: &Package, r: &Resolver<'_>, rows: &str) -> Result<Value> {
    let initial = plan(src, rows)?;
    let (other, _) = TestScope::inspect(id, p, r, || r.discover_mode(id, p, src, !p.test))?;
    let second = plan(src, &other.context("associated defaults need both configurations")?)?;
    ensure!(
        !initial.is_empty() && initial == second && initial.values().all(|v| v == "direct"),
        "associated defaults differ under cfg(test)"
    );
    let before = [r.fingerprints(id, p, src, false)?, r.fingerprints(id, p, src, true)?];
    let report = [r.report_fingerprints(id, p, src, false)?, r.report_fingerprints(id, p, src, true)?];
    let (expected, edits) = rewrite(src, &initial)?;
    let mut after = vec![];
    let mut comparisons = vec![];
    for ((test, original), stable) in [false, true].into_iter().zip(&before).zip(&report) {
        r.check_lints(id, p, src, test)?;
        let current = plan(src, &r.discover_mode(id, p, src, test)?)?;
        ensure!(
            current.len() == expected.len()
                && current.iter().all(|(site, via)| expected.get(&site.identity) == Some(via)),
            "associated default changed its source projection"
        );
        let now = r.fingerprints(id, p, src, test)?;
        let normalized = r.report_fingerprints(id, p, src, test)?;
        comparisons.push(comparison(original, &now, stable, &normalized)?);
        after.push(now);
    }
    let (tracked, unread) = crate::script::check_read_locations(&p.src, src, &before, &after)?;
    Ok(json!({"rule":"associated type defaults","classification":"experimental","edits":edits,
        "verification":"Checked rustc projections, direct or private type equalities and typed MIR with exact paths and again with the source root mapped to /bald-source. Digests cover the latter. remapped_records counts affected records.",
        "tracked_references":tracked,"comparisons":comparisons,"unchanged_and_unread":unread,
        "limit":"Module-level declarations with an explicit projection and one equality on a plain type parameter. The shared equality marker constrains arguments but does not normalize projections for callers. Check downstream bounds and inference."}))
}

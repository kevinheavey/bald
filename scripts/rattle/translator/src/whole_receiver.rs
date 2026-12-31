//! Rattle has no ordinary owned value for some Rust unsized types. When
//! every operation on a local trait uses a shared borrow, implement the
//! trait on that borrow. Do not change any implementation or caller body.
use crate::{graph::Package, resolve::Resolver, storage::at};
use anyhow::{Context, Result, bail, ensure};
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    ops::Range,
    path::{Path, PathBuf},
};
use syn::{FnArg, Type, TypeParamBound, spanned::Spanned};

#[cfg(test)]
mod c_string_tests;
pub(crate) mod c_strings;
#[cfg(test)]
mod tests;

#[derive(Debug, PartialEq, Eq, PartialOrd, Ord)]
struct Site {
    kind: String,
    owner: String,
    details: String,
}

#[derive(Debug, PartialEq, Eq)]
struct Location {
    file: PathBuf,
    span: Range<usize>,
}

#[derive(Default)]
struct Inspection {
    sites: BTreeMap<Site, Location>,
    facts: BTreeMap<String, String>,
    captures: BTreeSet<String>,
}

fn inspect(src: &Path, rows: &str) -> Result<Inspection> {
    let mut result = Inspection::default();
    let mut done = false;
    for row in rows.lines() {
        ensure!(!done, "unexpected output after receiver check");
        let cols = row.split('\t').collect::<Vec<_>>();
        match cols.as_slice() {
            ["site", kind, owner, start, end, details] => {
                let (file, i) = at(src, start).with_context(|| format!("locating {owner}"))?;
                let (other, j) = at(src, end)?;
                ensure!(file == other && i < j, "invalid declaration {owner}");
                let site = Site { kind: kind.to_string(), owner: owner.to_string(), details: details.to_string() };
                let old = result.sites.insert(site, Location { file, span: i..j });
                ensure!(old.is_none(), "repeated declaration {owner}");
            }
            ["unsupported", why, where_] => bail!("whole borrow at {where_}: {why}"),
            ["capture", _, _, _, _, _, _] => ensure!(result.captures.insert(row.to_owned()), "repeated capture"),
            ["complete"] => done = true,
            ["sig", _, _]
            | ["expr", _, _, _, _, _, _]
            | ["adj" | "op" | "view_call", _, _, _]
            | ["pat", _, _, _, _] => {
                let n = if cols[0] == "sig" { 2 } else { 3 };
                let key = cols[..n].join("\t");
                ensure!(result.facts.insert(key, cols[n..].join("\t")).is_none(), "repeated type observation");
            }
            _ => bail!("unexpected whole borrow record {row}"),
        }
    }
    ensure!(done && !result.sites.is_empty() && !result.facts.is_empty(), "incomplete whole borrow check");
    for site in result.sites.keys().filter(|s| matches!(s.kind.as_str(), "method" | "bound" | "view")) {
        ensure!(result.facts.contains_key(&format!("sig\t{}", site.owner)), "missing receiver signature");
    }
    Ok(result)
}

impl Inspection {
    fn compare(&self, other: &Self, test: bool) -> Result<()> {
        ensure!(self.sites.keys().eq(other.sites.keys()), "receiver declarations changed (test={test})");
        ensure!(self.captures == other.captures, "receiver captures changed (test={test})");
        if self.facts != other.facts {
            let key = self
                .facts
                .keys()
                .chain(other.facts.keys())
                .find(|k| self.facts.get(*k) != other.facts.get(*k))
                .context("missing receiver mismatch")?;
            bail!("receiver types or operations changed at {key} (test={test})");
        }
        Ok(())
    }

    fn summary(&self) -> Value {
        let count = |kind: &str| self.facts.keys().filter(|s| s.starts_with(kind)).count();
        json!({"expressions":count("expr\t"),"signatures":count("sig\t"),
               "patterns":count("pat\t"),"adjustments":count("adj\t"),"payloads":count("op\t"),"c_string_calls":count("view_call\t"),
               "local_shared_captures":self.captures})
    }
}

struct Edit {
    span: Range<usize>,
    text: String,
}

fn insert(offset: usize, text: &str) -> Edit {
    Edit { span: offset..offset, text: text.into() }
}

fn blank(token: impl Spanned) -> Edit {
    let span = token.span().byte_range();
    Edit { text: " ".repeat(span.len()), span }
}

fn plain(g: &syn::Generics) -> bool {
    g.params.is_empty() && g.where_clause.is_none()
}

fn named(ty: &Type, name: &str) -> bool {
    matches!(ty,Type::Path(p) if p.qself.is_none()&&p.path.is_ident(name))
}

fn bound(sig: &syn::Signature, var: &str, position: usize, edits: &mut Vec<Edit>) -> Result<()> {
    let param = sig.generics.type_params().find(|p| p.ident == var).context("missing path type parameter")?;
    ensure!(param.default.is_none() && param.attrs.is_empty(), "unexpected generic parameter");
    let groups = sig.generics.where_clause.iter().flat_map(|c| c.predicates.iter()).filter_map(|p| {
        if let syn::WherePredicate::Type(t) = p
            && t.lifetimes.is_none()
            && named(&t.bounded_ty, var)
        {
            Some(&t.bounds)
        } else {
            None
        }
    });
    let groups = std::iter::once(&param.bounds).chain(groups).filter(|x| !x.is_empty()).collect::<Vec<_>>();
    let [bounds] = groups.as_slice() else { bail!("split or missing bounds for {var}") };
    ensure!(bounds.len() == 2 && !bounds.trailing_punct(), "expected just a local trait and ?Sized for {var}");
    let mut sized = false;
    for b in *bounds {
        let TypeParamBound::Trait(t) = b else { bail!("additional constraint on {var}") };
        ensure!(t.paren_token.is_none() && t.lifetimes.is_none(), "complex trait bound for {var}");
        if let syn::TraitBoundModifier::Maybe(question) = &t.modifier {
            ensure!(t.path.is_ident("Sized") && !sized, "unexpected relaxed bound");
            // Preserve comments, source lines and token separation.
            edits.push(blank(question));
            edits.push(blank(&t.path));
            sized = true;
        } else {
            ensure!(t.path.segments.iter().all(|s| s.arguments.is_empty()), "generic receiver trait");
        }
    }
    ensure!(sized, "an already sized input can't be changed to the borrow");
    edits.push(blank(bounds.pairs().next().and_then(|p| p.punct().copied()).context("missing bound separator")?));
    let Some(FnArg::Typed(arg)) = sig.inputs.iter().nth(position) else { bail!("missing borrowed argument") };
    let Type::Reference(r) = &*arg.ty else { bail!("argument is not directly borrowed") };
    ensure!(r.mutability.is_none() && r.lifetime.is_none() && named(&r.elem, var), "unsupported borrow of {var}");
    ensure!(
        arg.attrs.is_empty() && matches!(&*arg.pat,syn::Pat::Ident(p) if p.by_ref.is_none()&&p.subpat.is_none()),
        "expected a plain parameter binding"
    );
    edits.push(blank(r.and_token));
    Ok(())
}

fn signature(text: &str) -> Result<syn::Signature> {
    if text.ends_with(';') {
        let decl = syn::parse_str::<syn::TraitItemFn>(text)?;
        ensure!(decl.default.is_none(), "default receiver method");
        Ok(decl.sig)
    } else {
        Ok(syn::parse_str::<syn::ImplItemFn>(&format!("{text} {{}}"))?.sig)
    }
}

fn edits(site: &Site, text: &str, trait_method: bool) -> Result<Vec<Edit>> {
    let mut edits = vec![];
    match site.kind.as_str() {
        "trait" => {
            let item = syn::parse_str::<syn::ItemTrait>(&format!("{text} {{}}"))?;
            ensure!(
                item.unsafety.is_none()
                    && item.auto_token.is_none()
                    && plain(&item.generics)
                    && item.colon_token.is_none()
                    && item.supertraits.is_empty(),
                "expected an ordinary local trait"
            );
            edits.push(insert(item.ident.span().byte_range().end, ": ::core::marker::Copy"));
        }
        "impl" => {
            let item = syn::parse_str::<syn::ItemImpl>(&format!("{text} {{}}"))?;
            ensure!(
                item.unsafety.is_none()
                    && item.defaultness.is_none()
                    && plain(&item.generics)
                    && matches!(item.trait_, Some((None, _, _))),
                "generic or qualified receiver implementation"
            );
            ensure!(
                matches!(&*item.self_ty,Type::Path(p) if p.qself.is_none()&&p.path.segments.iter().all(|s|s.arguments.is_empty()))
                    || matches!(&*item.self_ty,Type::Slice(s) if named(&s.elem,"u8")),
                "expected a concrete path or byte slice"
            );
            edits.push(insert(item.self_ty.span().byte_range().start, "&"));
        }
        "method" => {
            let sig = signature(text)?;
            ensure!(
                trait_method == text.ends_with(';') && sig.asyncness.is_none() && sig.abi.is_none(),
                "expected an ordinary receiver method without a default body"
            );
            let receiver = sig.receiver().context("missing receiver")?;
            ensure!(
                receiver.attrs.is_empty() && receiver.mutability.is_none() && receiver.colon_token.is_none(),
                "expected a plain shared receiver"
            );
            let Some((token, None)) = &receiver.reference else { bail!("receiver must be &self") };
            edits.push(blank(token));
        }
        "bound" => {
            let sig = signature(text)?;
            ensure!(sig.asyncness.is_none() && sig.abi.is_none(), "cannot change an async or foreign signature");
            for slot in site.details.split(',') {
                let fields = slot.split('@').collect::<Vec<_>>();
                let [var, position, _] = fields.as_slice() else { bail!("invalid receiver parameter") };
                bound(&sig, var, position.parse()?, &mut edits)?;
            }
        }
        key => bail!("unexpected receiver site {key}"),
    }
    ensure!(!edits.is_empty(), "empty declaration rewrite");
    Ok(edits)
}

fn rewrite(src: &Path, before: &Inspection, traits: &BTreeSet<&str>) -> Result<Vec<Value>> {
    let mut files: BTreeMap<&Path, Vec<(&Site, &Range<usize>)>> = BTreeMap::new();
    for (site, loc) in &before.sites {
        files.entry(&loc.file).or_default().push((site, &loc.span));
    }
    let mut reports = vec![];
    for (file, mut entries) in files {
        let mut text = fs::read_to_string(file)?;
        let mut end = text.len();
        entries.sort_by_key(|(_, r)| r.start);
        for (site, range) in entries.into_iter().rev() {
            ensure!(range.end <= end, "overlapping receiver declarations");
            end = range.start;
            let header = text.get(range.clone()).context("invalid receiver span")?;
            let mut edits = edits(site, header, traits.contains(site.details.as_str()))
                .with_context(|| format!("checking receiver declaration {}", site.owner))?;
            reports.push(json!({"file":file.strip_prefix(src)?,"byte":range.start,"end":range.end,
                "kind":site.kind,"owner":site.owner,"edits":edits.len(),
                "source_sha256":crate::reports::digest_bytes(header.as_bytes())}));
            edits.sort_by_key(|e| e.span.start);
            let mut limit = header.len();
            for Edit { span, text: replacement } in edits.into_iter().rev() {
                ensure!(span.end <= limit, "overlapping receiver edits");
                limit = span.start;
                let absolute = range.start + span.start..range.start + span.end;
                ensure!(text.get(absolute.clone()).is_some(), "invalid receiver token span");
                text.replace_range(absolute, &replacement);
            }
        }
        fs::write(file, text)?;
    }
    Ok(reports)
}

pub(crate) fn apply(src: &Path, id: &str, p: &Package, r: &Resolver<'_>, records: &str) -> Result<Option<Value>> {
    let traits = records.lines().filter_map(|s| s.strip_prefix("whole_receiver\t")).collect::<BTreeSet<_>>();
    if traits.is_empty() {
        return Ok(None);
    }
    let names = traits.iter().copied().collect::<Vec<_>>().join("\n");
    let check = |test, after| inspect(src, &r.whole_receiver(id, p, src, test, &names, after)?);
    let lib = check(false, false)?;
    let tests = check(true, false)?;
    ensure!(lib.sites == tests.sites, "different receiver declarations in library and tests");
    let edits = rewrite(src, &lib, &traits)?;
    lib.compare(&check(false, true)?, false)?;
    tests.compare(&check(true, true)?, true)?;
    Ok(Some(json!({"rule":"borrowed trait receivers","classification":"experimental",
        "traits":traits,"edits":edits,"checked":["library","test"],
        "library":lib.summary(),"test":tests.summary(),
        "limit":"The generated trait is implemented on shared borrows. Check callers, explicit type arguments and new implementations separately."})))
}

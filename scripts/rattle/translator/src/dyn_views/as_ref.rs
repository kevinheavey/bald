//! Rattle's AsRef<T> requires a sized T. Use the complete expected
//! reference as the type parameter, preserving distinct auto-trait sets.
//! This intermediate spelling also compiles as Rust, so rustc can check
//! the original callers again before we publish anything.
use super::{implementation, lifetime, position, static_bound};
use crate::{graph::Package, resolve::Resolver};
use anyhow::{Context, Result, bail, ensure};
use serde_json::{Value, json};
use std::{collections::BTreeMap, fs, path::Path};
use syn::{ImplItem, ItemImpl, ReturnType, Type, spanned::Spanned};

type Groups<'a> = BTreeMap<&'a str, BTreeMap<&'a str, &'a str>>;

pub(super) fn needed(records: &str) -> bool {
    records.lines().any(|l| l.starts_with("view_impl\t") && !l.ends_with("\tother"))
}

fn groups(records: &str) -> Result<Groups<'_>> {
    let mut sites = BTreeMap::new();
    let mut all = Groups::new();
    for line in records.lines() {
        if let Some(site) = line.strip_prefix("trait_impl\t") {
            *sites.entry(site).or_insert(0) += 1;
        }
        if let Some(row) = line.strip_prefix("view_impl\t") {
            let (owner, row) = row.split_once('\t').context("missing view owner")?;
            let (site, target) = row.split_once('\t').context("missing view target")?;
            all.entry(owner).or_default().insert(site, target);
        }
    }
    all.retain(|_, group| group.values().any(|t| *t != "other"));
    for group in all.values() {
        for (site, target) in group {
            ensure!(*site != "expanded" && sites.get(site) == Some(&1), "ambiguous dyn AsRef at {site}");
            ensure!(*target != "other", "mixed dyn and other AsRef implementations on the same owner");
        }
    }
    Ok(all)
}

fn layout<'a>(groups: &Groups<'a>) -> Vec<Vec<&'a str>> {
    let mut layout: Vec<_> = groups.values().map(|g| g.keys().copied().collect()).collect();
    layout.sort();
    layout
}

fn calls<'a>(records: &'a str, selected: &Groups<'_>, expected: &str) -> Result<Vec<(&'a str, &'a str)>> {
    let mut result = vec![];
    for row in records.lines().filter_map(|l| l.strip_prefix("view_call\t")) {
        let (owner, row) = row.split_once('\t').context("missing view receiver")?;
        let Some(group) = selected.get(owner) else { continue };
        let (kind, target) = row.split_once('\t').context("missing view selection")?;
        ensure!(kind == expected, "unsupported {kind} AsRef call on dyn owner, expected {expected}");
        ensure!(group.values().any(|t| *t == target), "unknown dyn AsRef output");
        result.push((owner, target));
    }
    Ok(result)
}

fn helper(owner: &str, name: &str, lt: &str) -> String {
    format!(
        r#"
#[doc(hidden)]
pub trait {name}<{lt}, V> {{
    fn __bald_borrow(&{lt} self) -> V;
}}

impl {owner} {{
    /// Borrow as the requested trait object.
    #[inline(always)]
    pub fn as_ref<{lt}, V>(&{lt} self) -> V where Self: {name}<{lt}, V> {{
        <Self as {name}<{lt}, V>>::__bald_borrow(self)
    }}
}}
"#
    )
}

fn borrow(item: &ItemImpl) -> Result<(&syn::ImplItemFn, &syn::TypeReference)> {
    let [ImplItem::Fn(f)] = item.items.as_slice() else { bail!("expected one dyn as_ref method") };
    let r = f.sig.receiver().context("missing dyn as_ref receiver")?;
    let ReturnType::Type(_, ret) = &f.sig.output else { bail!("missing dyn as_ref output") };
    let Type::Reference(ret) = ret.as_ref() else { bail!("expected a borrowed dyn output") };
    let Type::Paren(group) = ret.elem.as_ref() else { bail!("expected an explicit dyn object lifetime") };
    let Type::TraitObject(obj) = group.elem.as_ref() else { bail!("indirect dyn as_ref output") };
    ensure!(
        f.sig.ident == "as_ref"
            && f.sig.inputs.len() == 1
            && f.sig.generics.params.is_empty()
            && f.sig.generics.where_clause.is_none()
            && r.colon_token.is_none()
            && r.attrs.is_empty()
            && matches!(r.reference, Some((_, None)))
            && r.mutability.is_none()
            && ret.mutability.is_none()
            && ret.lifetime.is_none()
            && obj.dyn_token.is_some()
            && static_bound(obj)?
            && f.attrs.iter().all(|a| ["inline", "doc", "allow", "expect"].iter().any(|k| a.path().is_ident(k))),
        "unsupported dyn as_ref signature"
    );
    Ok((f, ret))
}

fn lower(src: &Path, selected: &Groups<'_>) -> Result<Vec<Value>> {
    let mut changes = vec![];
    let mut files = BTreeMap::new();
    for group in selected.values() {
        let mut owner_file = None;
        for &site in group.keys() {
            let (file, at) = position(site, src)?;
            ensure!(*owner_file.get_or_insert_with(|| file.clone()) == file, "dyn AsRef impls span different files");
            files.entry(file).or_insert_with(Vec::new).push(at);
        }
    }
    for (file, sites) in files {
        let path = src.join(&file);
        let text = fs::read_to_string(&path)?;
        let parsed = syn::parse_file(&text)?;
        let lt = lifetime(&text);
        let mut edits = vec![];
        let mut additions = BTreeMap::new();
        for at in sites {
            let imp = implementation(&parsed, at)?;
            let owner = &text[imp.self_ty.span().byte_range()];
            let name = format!("__BaldDynViewFor{}", owner.trim_start_matches("r#"));
            ensure!(!text.contains(&name) && !text.contains("__bald_borrow"), "dyn AsRef helper name collision");
            additions.entry(name.clone()).or_insert_with(|| helper(owner, &name, &lt));
            let (f, ret) = borrow(imp)?;
            let ty = &text[ret.elem.span().byte_range()];
            let (_, tr, _) = imp.trait_.as_ref().context("missing AsRef trait")?;
            edits.push((at..tr.span().byte_range().end, format!("impl<{lt}> {name}<{lt}, &{lt} {ty}>")));
            edits.push((
                f.sig.ident.span().byte_range().start..ret.span().byte_range().end,
                format!("__bald_borrow(&{lt} self) -> &{lt} {ty}"),
            ));
            changes.push(json!({"classification":"compatibility","rule":"dyn AsRef","owner":owner,
                "file":file,"byte":at,"output":ty,"helper":name,
                "verification":"rustc checked original and rewritten method selections in library and test modes",
                "limit":"Inherent as_ref for borrowed dyn results. The standard AsRef<dyn ...> bound is unavailable."}));
        }
        let mut output = text;
        edits.sort_by_key(|(range, _)| std::cmp::Reverse(range.start));
        let mut end = output.len();
        for (range, replacement) in edits {
            ensure!(range.end <= end, "overlapping dyn AsRef edits");
            end = range.start;
            output.replace_range(range, &replacement);
        }
        for item in additions.values() {
            output.push_str(item);
        }
        fs::write(path, output)?;
    }
    Ok(changes)
}

pub(super) fn apply(src: &Path, id: &str, p: &Package, resolver: &Resolver<'_>, records: &str) -> Result<Vec<Value>> {
    let other = resolver.inspect_mode(id, p, src, !p.test).context("checking alternate dyn AsRef configuration")?;
    let selected = groups(records)?;
    let alternate = groups(&other)?;
    ensure!(layout(&selected) == layout(&alternate), "dyn AsRef implementations differ in test mode");
    let before = calls(records, &selected, "standard")?;
    let before_test = calls(&other, &alternate, "standard")?;
    let changes = lower(src, &selected)?;
    let inspect = |test| resolver.inspect_mode(id, p, src, test).context("rechecking dyn AsRef callers");
    let after = inspect(p.test)?;
    let after_test = inspect(!p.test)?;
    ensure!(
        before == calls(&after, &selected, "inherent")? && before_test == calls(&after_test, &alternate, "inherent")?,
        "dyn AsRef method selection changed"
    );
    Ok(changes)
}

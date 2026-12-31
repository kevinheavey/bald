//! Private Copy unions with explicit constructors and shared reads.
//! Preserve the untagged byte representation, including nested layouts.
use crate::{graph::Package, resolve::Resolver};
use anyhow::{Context, Result, bail, ensure};
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    fmt::Write as _,
    fs,
    ops::Range,
    path::{Path, PathBuf},
};
use syn::{punctuated::Punctuated, spanned::Spanned};
mod inventory;
mod records;
mod storage;
#[cfg(test)]
mod tests;
use inventory::Inventory;

fn derives(attrs: &[syn::Attribute]) -> Result<BTreeSet<String>> {
    let mut result = BTreeSet::new();
    for attr in attrs {
        if attr.path().is_ident("doc") || attr.path().is_ident("cfg") {
            continue;
        }
        ensure!(
            attr.path().is_ident("derive") && result.is_empty(),
            "unexpected representation, derive or attribute in union layout"
        );
        for item in attr.parse_args_with(Punctuated::<syn::Ident, syn::Token![,]>::parse_terminated)? {
            ensure!(result.insert(item.to_string()), "duplicate union record derive");
        }
    }
    Ok(result)
}

struct Edits<'a> {
    text: &'a str,
    calls: &'a mut BTreeSet<String>,
    changes: Vec<(Range<usize>, String)>,
    ordered: &'a mut Vec<Value>,
    extra: String,
}

impl Edits<'_> {
    fn source(&self, span: proc_macro2::Span) -> Result<String> {
        Ok(self.text.get(span.byte_range()).context("invalid union source span")?.to_owned())
    }
}

fn rewrite(src: &Path, data: &Inventory) -> Result<Vec<Value>> {
    let mut records = BTreeMap::<PathBuf, BTreeMap<usize, Vec<&inventory::Shape>>>::new();
    for layout in data.shapes.values() {
        records.entry(layout.location.file.clone()).or_default().entry(layout.location.byte).or_default().push(layout);
    }
    let mut files = vec![];
    crate::specialize::files(src, &mut files)?;
    for path in files {
        ensure!(!fs::read_to_string(path)?.contains("__ov_"), "union helper name collision");
    }
    let mut ordered = vec![];
    let mut calls = BTreeSet::new();
    for (file, mut wanted) in records {
        let path = src.join(&file);
        let text = fs::read_to_string(&path)?;
        let syntax = syn::parse_file(&text)?;
        let mut plan =
            Edits { text: &text, calls: &mut calls, changes: vec![], ordered: &mut ordered, extra: String::new() };
        let mut names = BTreeMap::new();
        for item in &syntax.items {
            match item {
                syn::Item::Union(item)
                    if let Some(instances) = wanted.remove(&item.ident.span().byte_range().start) =>
                {
                    ensure!(instances.len() == 1 && instances[0].storage, "ambiguous union declaration");
                    let record = instances[0];
                    storage::lower(&mut plan, item, record, data)?;
                    names.insert(&record.identity, item.ident.to_string());
                }
                syn::Item::Struct(item)
                    if let Some(instances) = wanted.remove(&item.ident.span().byte_range().start) =>
                {
                    let first = instances[0];
                    ensure!(
                        !first.storage && instances.iter().all(|s| s.identity == first.identity),
                        "ambiguous record declaration"
                    );
                    records::lower(&mut plan, item, &instances, data)
                        .with_context(|| format!("layout of {}", first.identity))?;
                }
                _ => {}
            }
        }
        ensure!(wanted.is_empty(), "expected module-level records in {}", file.display());
        for op in data.operations.iter().filter(|op| op.location.file == file) {
            let name = names.get(&op.record).context("unresolved local union name")?;
            plan.changes.push((op.location.byte..op.end, storage::use_site(&text, name, op)?));
        }
        plan.changes.sort_by_key(|(range, _)| range.start);
        let mut result = String::new();
        let mut cursor = 0;
        for (range, replacement) in plan.changes {
            result.push_str(text.get(cursor..range.start).context("overlapping union edits")?);
            result.push_str(&replacement);
            cursor = range.end;
        }
        result.push_str(text.get(cursor..).context("invalid union edits")?);
        result.push_str(&plan.extra);
        fs::write(path, result)?;
    }
    for (key, layout) in &data.shapes {
        ensure!(!layout.generic || calls.contains(key), "unchecked generic record {key}");
    }
    Ok(ordered)
}

pub(super) fn apply(src: &Path, id: &str, p: &Package, r: &Resolver<'_>, records: &str) -> Result<Value> {
    ensure!(
        p.edition != "2015" && crate::script::archive::dependencies(p).is_empty(),
        "union layout with foreign archive or legacy edition"
    );
    let names = inventory::roots(records)?;
    ensure!(
        !names.is_empty() && names == inventory::roots(&r.discover_mode(id, p, src, !p.test)?)?,
        "union declarations differ under cfg(test)"
    );
    let roots = names.iter().cloned().collect::<Vec<_>>().join("|");
    let capture = |test, select: &str, before| {
        inventory::read(src, &r.overlap(id, p, src, test, &roots, select)?, &names, before)
    };
    let data = capture(false, "", true)?;
    ensure!(data == capture(true, "", true)?, "union operations or layouts differ under cfg(test)");
    let select = data
        .shapes
        .values()
        .filter(|s| !s.storage)
        .map(|s| s.identity.as_str())
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect::<Vec<_>>()
        .join("|");
    let lib = r.forward(id, p, src, false)?;
    let tests = r.forward(id, p, src, true)?;
    let ordered = rewrite(src, &data)?;
    let mut after = vec![];
    for test in [false, true] {
        r.check_lints(id, p, src, test)?;
        data.compare(&capture(test, &select, false)?)?;
        after.push(r.forward(id, p, src, test)?);
    }
    let tracked = crate::script::check_forward_locations(&p.src, src, &lib, Some(&tests), &after)?;
    Ok(json!({"rule":"private union storage","classification":"experimental","tracked_references":tracked,
        "inventory":data,"reordered":ordered,
        "verification":"Two Rust configurations check field types, calls, size, alignment and offsets. Generated const assertions check target layout.",
        "limit":"Untagged Copy storage. Unsafe callers remain responsible for selecting an initialized field. No separate allocation or implicit active-field checks."}))
}

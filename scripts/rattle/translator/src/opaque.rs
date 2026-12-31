//! Keep the tag nominal and transparent, with its original C void type.
//! MaybeUninit supplies droppable storage in Rattle. Only pointers are live.
use crate::{graph::Package, resolve::Resolver, storage::at};
use anyhow::{Context, Result, ensure};
use serde_json::{Value, json};
use std::{
    collections::BTreeMap,
    fs,
    path::{Path, PathBuf},
};
use syn::spanned::Spanned;

pub(crate) mod conversions;
#[cfg(test)]
mod tests;

#[derive(Debug, PartialEq, Eq)]
struct Site {
    file: PathBuf,
    start: usize,
    end: usize,
    uses: usize,
}
type Sites = BTreeMap<String, Site>;

pub fn candidate(rows: &str) -> bool {
    rows.lines().any(|row| row.starts_with("opaque_tag\toriginal\t"))
}

fn sites(src: &Path, rows: &str, wanted: &str) -> Result<Sites> {
    let mut found = Sites::new();
    for line in rows.lines().filter(|line| line.starts_with("opaque_tag\t")) {
        let fields = line.split('\t').collect::<Vec<_>>();
        let ["opaque_tag", state, begin, finish, count, path] = fields.as_slice() else {
            anyhow::bail!("invalid tag record")
        };
        if *state != wanted {
            continue;
        }
        let name = path.strip_prefix("::").context("expected a qualified tag path")?;
        let (file, start) = at(src, begin)?;
        let (other, end) = at(src, finish)?;
        let uses = count.parse()?;
        ensure!(start < end && file == other && uses > 0 && !name.is_empty(), "invalid pointer tag site");
        ensure!(found.insert(name.to_owned(), Site { file, start, end, uses }).is_none(), "duplicate pointer tag");
    }
    Ok(found)
}

fn validate(code: &str, name: &str, site: &Site) -> Result<()> {
    let file = syn::parse_file(code)?;
    let ok = file.items.iter().any(|item| {
        let syn::Item::Struct(s) = item else { return false };
        let syn::Fields::Unnamed(fields) = &s.fields else { return false };
        let Some(f) = fields.unnamed.first() else { return false };
        s.ident == name.rsplit("::").next().unwrap()
            && fields.unnamed.len() == 1
            && f.attrs.is_empty()
            && matches!(f.vis, syn::Visibility::Inherited)
            && matches!(f.ty, syn::Type::Path(_))
            && f.ty.span().byte_range() == (site.start..site.end)
            && s.attrs.iter().all(|a| ["doc", "repr", "allow"].iter().any(|k| a.path().is_ident(k)))
    });
    ensure!(ok, "expected a private transparent C void field in a module-level tag");
    Ok(())
}

fn rewrite(src: &Path, before: &Sites) -> Result<(Sites, Vec<Value>)> {
    let mut grouped = BTreeMap::<_, Vec<_>>::new();
    for (name, site) in before {
        grouped.entry(&site.file).or_default().push((name, site));
    }
    let mut expected = Sites::new();
    let mut edits = vec![];
    for (file, mut records) in grouped {
        records.sort_by_key(|(_, s)| s.start);
        let code = fs::read_to_string(file)?;
        let mut changed = String::new();
        let mut pos = 0;
        for (name, site) in records {
            validate(&code, name, site)?;
            changed.push_str(code.get(pos..site.start).context("overlapping opaque fields")?);
            let field = &code[site.start..site.end];
            let new = format!("::core::mem::MaybeUninit<{field}>");
            let start = changed.len();
            changed.push_str(&new);
            pos = site.end;
            expected.insert(name.clone(), Site { file: file.clone(), start, end: changed.len(), uses: site.uses });
            edits.push(json!({"path":file.strip_prefix(src)?, "byte":site.start,"name":name,
                "field":field,"replacement":new,"pointers":site.uses,"size":1,"alignment":1}));
        }
        changed.push_str(&code[pos..]);
        syn::parse_file(&changed)?;
        fs::write(file, changed)?;
    }
    Ok((expected, edits))
}

fn compare(old: &str, current: &str, before: &Sites) -> Result<()> {
    let mut edits = BTreeMap::new();
    for name in before.keys() {
        let header = |ty: &str| format!("fn {name}(_1: {ty}) -> {name} {{\n");
        edits.insert(
            header("core::ffi::c_void"),
            (header("core::mem::maybe_uninit::MaybeUninit<core::ffi::c_void>"), 0),
        );
    }
    let mut new = current.split_inclusive('\n');
    for (index, prior) in old.split_inclusive('\n').enumerate() {
        let expected = if let Some((updated, count)) = edits.get_mut(prior) {
            *count += 1;
            updated.as_str()
        } else {
            prior
        };
        ensure!(
            new.next() == Some(expected),
            "MIR changed outside an opaque tag constructor signature at line {}",
            index + 1
        );
    }
    // The pinned compiler emits the runtime and CTFE constructors.
    ensure!(new.next().is_none() && edits.values().all(|(_, count)| *count == 2), "missing or extra tag constructor");
    Ok(())
}

pub fn apply(src: &Path, id: &str, p: &Package, r: &Resolver<'_>, facts: &str) -> Result<Value> {
    let before = sites(src, facts, "original")?;
    ensure!(
        !before.is_empty() && before == sites(src, &r.discover_mode(id, p, src, !p.test)?, "original")?,
        "opaque pointer tags differ under cfg(test)"
    );
    let mir = [r.qualified_mir(id, p, src, false)?, r.qualified_mir(id, p, src, true)?];
    let (expected, edits) = rewrite(src, &before)?;
    for (test, old) in [false, true].into_iter().zip(mir) {
        r.check_lints(id, p, src, test)?;
        let evidence = r.discover_mode(id, p, src, test)?;
        let found = sites(src, &evidence, "storage")?;
        ensure!(
            !candidate(&evidence) && expected.iter().all(|(key, v)| found.get(key) == Some(v)),
            "changed opaque tag layout or pointer uses"
        );
        compare(&old, &r.qualified_mir(id, p, src, test)?, &before)?;
    }
    Ok(json!({"rule":"opaque pointer tag storage","classification":"experimental","sites":edits,
        "verification":"One-byte size and alignment, no drop glue, only raw pointer uses. Checked both Rust MIR modes. Only signatures of the two unused constructors may differ.",
        "limit":"Private transparent C void tags only. MaybeUninit leaves the pointer type and field layout intact. Any by-value use needs separate review."}))
}

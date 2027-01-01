//! Keep the original projected field and representation. A blanket trait
//! exposes its exact type through a non-generic member, which the target
//! can use in equality bounds. Helpers move or reborrow the same value.
mod render;
mod syntax;
#[cfg(test)]
mod tests;

use crate::{
    checked_edits::Edits,
    graph::Package,
    reports::digest_bytes,
    resolve::{Layer, Resolver},
    storage::at,
};
use anyhow::{Context, Result, bail, ensure};
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    ops::Range,
    path::{Path, PathBuf},
};
use syn::spanned::Spanned;

pub const MANIFEST: &str = "array-projections.json";

pub fn candidate(facts: &str) -> bool {
    facts.lines().any(|row| row.starts_with("array_bound\t"))
}

fn records(facts: &str) -> Result<BTreeSet<&str>> {
    let mut rows = BTreeSet::new();
    for row in facts.lines().filter(|row| row.starts_with("array_")) {
        ensure!(rows.insert(row), "duplicate array projection evidence");
    }
    Ok(rows)
}

struct Family<'a> {
    path: &'a str,
    member: &'a str,
    parameter: &'a str,
    module: String,
    count: usize,
}
struct Bound<'a> {
    family: &'a Family<'a>,
    owner: &'a str,
    element: &'a str,
    len: &'a str,
}

struct Source {
    file: PathBuf,
    text: String,
    ast: syn::File,
}

impl Source {
    fn read(file: PathBuf) -> Result<Self> {
        let text = fs::read_to_string(&file)?;
        let ast = syn::parse_file(&text)?;
        Ok(Self { file, text, ast })
    }
    fn span(&self, src: &Path, start: usize, last: &str) -> Result<Range<usize>> {
        let (path, end) = at(src, last)?;
        ensure!(
            path == self.file && start < end && self.text.get(start..end).is_some(),
            "invalid array projection range"
        );
        Ok(start..end)
    }
}

fn plan(src: &Path, rows: BTreeSet<&str>) -> Result<(Vec<Value>, Value)> {
    let mut families = BTreeMap::new();
    let mut ranges = BTreeSet::new();
    let mut declarations = BTreeMap::new();
    let mut inventory = BTreeMap::new();
    let mut edits = Edits::default();
    let mut files = BTreeMap::new();
    let rows = rows.iter().map(|line| line.split('\t').collect::<Vec<_>>()).collect::<Vec<_>>();
    for row in &rows {
        match row.as_slice() {
            ["array_invalid", path] => bail!("unverified storage behind array range bounds on {path}"),
            ["array_family", path, member, param, count] => {
                let path = *path;
                let path_id = format!("crate{path}");
                syn::parse_str::<syn::Path>(&path_id)?;
                for name in [member, param] {
                    syn::parse_str::<syn::Ident>(name)?;
                }
                let module = format!("__bald_array_{}", &digest_bytes(path.as_bytes())[..16]);
                let count = count.parse::<usize>()?;
                inventory.insert(path, json!({"module":module,"member":member,"array_implementations":count}));
                let family = Family { path, member, parameter: param, module, count };
                ensure!(families.insert(path, family).is_none(), "multiple array members for one trait");
            }
            _ => {}
        }
    }
    for row in &rows {
        if let ["array_bound", key, site, _, owner, element, len] = row.as_slice() {
            let family = families.get(key).context("missing array family")?;
            let bound = Bound { family, owner, element, len };
            ensure!(declarations.insert(*site, bound).is_none(), "reused array equality");
        }
    }
    let declaration = |site: &str| declarations.get(site).context("unresolved array equality");
    for row in &rows {
        let fields = row.as_slice();
        let first = match fields {
            ["array_family", ..] => continue,
            ["array_bound", _, start, _, _, _, _]
            | ["array_return", _, start, _]
            | ["array_const", _, start, _]
            | ["array_range", _, _, start, _]
            | ["array_use", _, _, start, _] => *start,
            _ => bail!("invalid array projection evidence"),
        };
        let (file, start) = at(src, first)?;
        if !files.contains_key(&file) {
            files.insert(file.clone(), Source::read(file.clone())?);
        }
        let source = &files[&file];
        let span = |last: &str| source.span(src, start, last);
        let (where_, text, key, action) = match fields {
            ["array_bound", _, site, last, ..] => {
                let d = declaration(site)?;
                let (place, new) = source.equality(span(last)?, d)?;
                (place, new, d.family.path, "storage equality")
            }
            ["array_return", site, _, name] => {
                let d = declaration(site)?;
                let place = source.output(start, d.owner)?;
                syn::parse_str::<syn::Ident>(name)?;
                (place, format!("Self::{name}"), d.family.path, "associated output")
            }
            ["array_range", key, role, _, last] => {
                let family = families.get(key).context("missing array range family")?;
                ensure!(family.count > 0 && ranges.insert((*key, *role)), "unverified or repeated array range bound");
                let place = span(last)?;
                let new = render::range_bound(family, role, &source.text[place.clone()])?;
                (place, new, family.path, "range access")
            }
            ["array_use", site, role, _, last] => {
                let d = declaration(site)?;
                let place = span(last)?;
                let (new, action) = render::access(d, role, &source.text[place.clone()])?;
                (place, new, d.family.path, action)
            }
            ["array_const", role, _, last] => {
                let place = span(last)?;
                let new = render::constant(role, &source.text[place.clone()])?;
                (place, new, *role, "const operation")
            }
            _ => unreachable!(),
        };
        edits.push(src, &file, where_, text, key, action)?;
    }
    if !families.is_empty() {
        let root = src.join("lib.rs");
        let original = fs::read_to_string(&root)?;
        let mut extra = String::new();
        for f in families.values() {
            ensure!(
                !original.contains(&f.module) && files.values().all(|source| !source.text.contains(&f.module)),
                "array helper collision"
            );
            ensure!(declarations.values().any(|d| d.family.path == f.path), "missing array equality");
            extra.push_str(&render::module(f, &ranges));
        }
        syn::parse_file(&extra)?;
        edits.push(src, &root, original.len()..original.len(), extra, "arrays", "typed storage helpers")?;
    }
    Ok((edits.write(src)?, json!(inventory)))
}

pub fn apply(
    src: &Path,
    id: &str,
    p: &Package,
    r: &Resolver<'_>,
    forwarded: Option<&crate::forward::Applied>,
) -> Result<Value> {
    let package = src.parent().context("missing array package")?;
    let input = r.discover_mode(id, p, src, false)?;
    let (tests, scope) = crate::test_scope::TestScope::inspect(id, p, r, || r.discover_mode(id, p, src, true))?;
    let tests = tests.context("array projections require test metadata")?;
    let lib = records(&input)?;
    ensure!(lib == records(&tests)?, "array projections differ between library and tests");
    if !lib.is_empty() && forwarded.is_none() {
        crate::script::check_locations(src)?;
    }
    let (sites, families) = plan(src, lib)?;
    let calls = r.check_overlay(Layer::Arrays, id, p, src, &scope)?;
    if let Some(first) = forwarded {
        first.recheck(p, src, &calls)?;
    }
    crate::save_json(&package.join(MANIFEST), &families)?;
    if sites.is_empty() {
        ensure!(families == json!({}), "array family was never emitted");
        return Ok(json!({"rule":"array storage dependency","classification":"evidence",
            "families":families,"sites":sites,"checked":["library","test"]}));
    }
    Ok(json!({"rule":"array storage projections","classification":"experimental",
        "families":families,"sites":sites,
        "limit":"A blanket identity trait exposes array equalities to the target. Range bounds use array views over the checked implementations. Downstream units must recheck against the resulting traits."}))
}

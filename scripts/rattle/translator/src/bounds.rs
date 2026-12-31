//! Rust permits implementation methods with fewer requirements than the
//! trait. Rattle checks written bounds. Use the original caller requirement
//! only when rustc found the implementation's exact instantiated supertrait.
//! Also spell Iterator::Item bounds on the trait that declares Item.
pub mod calls;
pub mod outlives;
pub mod pair;
#[cfg(test)]
mod tests;
use crate::{graph::Package, resolve::Resolver, storage::at, test_scope::TestScope};
use anyhow::{Context, Result, bail, ensure};
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Path, PathBuf},
};
use syn::{PathArguments, spanned::Spanned};

fn checked_bounds<F>(
    src: &Path,
    id: &str,
    p: &Package,
    r: &Resolver<'_>,
    rule: &str,
    stage: impl FnOnce() -> Result<(Vec<Value>, F)>,
) -> Result<Value>
where
    F: Fn(&str, bool) -> Result<()>,
{
    let library = r.forward(id, p, src, false)?;
    let tests = r.forward(id, p, src, true)?;
    let before = [r.qualified_mir(id, p, src, false)?, r.qualified_mir(id, p, src, true)?];
    let (sites, recheck) = stage()?;
    let mut after = vec![];
    let mut hashes = vec![];
    let mut remapped = vec![];
    for (test, old) in [false, true].into_iter().zip(before) {
        r.check_lints(id, p, src, test)?;
        recheck(&r.discover_mode(id, p, src, test)?, test)?;
        let mir = r.qualified_mir(id, p, src, test)?;
        remapped.push(crate::mir_labels::compare(&old, &mir)?);
        hashes.push(r.mir_digest(id, p, src, test, &mir)?);
        after.push(r.forward(id, p, src, test)?);
    }
    let tracked = crate::script::check_forward_locations(&p.src, src, &library, Some(&tests), &after)?;
    Ok(json!({"rule":rule,"classification":"compatibility","sites":sites,
        "rust_mir_sha256":hashes,"tracked_references":tracked,"renumbered_allocations":remapped,
        "verification":"Resolved trait and associated type in both configurations. Qualified Rust MIR compared."}))
}

pub fn candidate(records: &str) -> bool {
    records.lines().any(|s| {
        s.starts_with("method_bound\t") || s.starts_with("iterator_item_bound\t") || s.starts_with("map_projection\t")
    })
}

#[derive(PartialEq, Eq)]
struct Edit {
    end: usize,
    text: String,
    declaration: Option<(PathBuf, usize)>,
    projection: Option<String>,
}
type Sites = BTreeMap<PathBuf, BTreeMap<usize, Edit>>;
struct Plan {
    edits: Sites,
    methods: BTreeSet<String>,
}

fn path(s: &str) -> Result<syn::Path> {
    ensure!(!s.contains(['!', '\n', '\r']), "unsupported trait bound syntax");
    let bound = syn::parse_str::<syn::TraitBound>(s)?;
    ensure!(
        bound.lifetimes.is_none()
            && bound.paren_token.is_none()
            && matches!(bound.modifier, syn::TraitBoundModifier::None),
        "unsupported trait bound modifiers"
    );
    Ok(bound.path)
}

fn plan(src: &Path, records: &str) -> Result<Plan> {
    let mut edits = Sites::new();
    let mut methods = BTreeSet::new();
    for row in records.lines() {
        let fields = row.split('\t').collect::<Vec<_>>();
        let mut projection = None;
        let (lo, hi, decl) = match fields.as_slice() {
            ["method_bound", key, a, b, d, e] => {
                ensure!(methods.insert(key.to_string()), "ambiguous method bound");
                (*a, *b, Some((*d, *e)))
            }
            ["iterator_item_bound", a, b] => (*a, *b, None),
            ["map_projection", a, b, key, param, d, e] => {
                projection = Some((key.to_string(), *param));
                (*a, *b, Some((*d, *e)))
            }
            ["method_bound" | "iterator_item_bound" | "map_projection", ..] => bail!("invalid bound identity"),
            _ => continue,
        };
        let (file, start) = at(src, lo)?;
        let (other, end) = at(src, hi)?;
        ensure!(file == other && start < end, "invalid impl bound span");
        let input = fs::read_to_string(&file)?;
        let s = input.get(start..end).context("invalid bound span")?;
        let old = path(s)?;
        let (text, declaration) = if let Some((a, b)) = decl {
            let (owner, begin) = at(src, a)?;
            let (same, last) = at(src, b)?;
            ensure!(owner == same && begin < last, "invalid trait bound span");
            let code = fs::read_to_string(&owner)?;
            let raw = code.get(begin..last).context("missing original trait bound")?;
            path(raw)?;
            let replacement = if let Some((_, param)) = &projection {
                ensure!(
                    owner == file
                        && old.segments.last().is_some_and(|s| s.ident == "as_ref")
                        && old.segments.iter().all(|s| s.arguments.is_none()),
                    "unexpected mapped AsRef item"
                );
                let name = syn::parse_str::<syn::Ident>(param)
                    .or_else(|_| syn::parse_str::<syn::Ident>(&format!("r#{param}")))?;
                format!("<{name} as {raw}>::as_ref")
            } else {
                raw.to_string()
            };
            (replacement, Some((owner, begin)))
        } else {
            let last = old.segments.last().context("empty iterator bound")?;
            let PathArguments::AngleBracketed(ref args) = last.arguments else { bail!("missing iterator arguments") };
            let range = args.span().byte_range();
            let generic = s.get(range.clone()).context("invalid item arguments")?;
            ensure!(range.end == s.len(), "unexpected iterator path suffix");
            (format!("::core::iter::Iterator{generic} + {}", &s[..range.start]), None)
        };
        let item = Edit { end, text, declaration, projection: projection.map(|(key, _)| key) };
        ensure!(edits.entry(file).or_default().insert(start, item).is_none(), "duplicate trait bound");
    }
    ensure!(!edits.is_empty(), "no common explicit trait bound");
    Ok(Plan { edits, methods })
}

#[derive(Default, Clone)]
struct Recheck {
    iterators: BTreeSet<(PathBuf, usize)>,
    projections: BTreeSet<(PathBuf, usize, String)>,
}
fn stage(src: &Path, edits: Sites) -> Result<(Vec<Value>, Recheck)> {
    let mut details = vec![];
    let mut verify = Recheck::default();
    for (file, rows) in edits {
        let text = fs::read_to_string(&file)?;
        let mut changed = String::new();
        let mut from = 0;
        for (lo, item) in rows {
            changed.push_str(text.get(from..lo).context("overlapping trait requirements")?);
            if changed.ends_with(':') && item.text.starts_with("::") {
                changed.push(' ');
            }
            let origin = if let Some((owner, byte)) = item.declaration {
                if let Some(key) = item.projection {
                    verify.projections.insert((file.clone(), changed.len(), key));
                }
                json!({"trait":owner.strip_prefix(src)?,"byte":byte})
            } else {
                verify.iterators.insert((file.clone(), changed.len()));
                json!("Iterator::Item")
            };
            details.push(json!({"file":file.strip_prefix(src)?,"byte":lo,"before":&text[lo..item.end],
                "after":item.text,"source":origin}));
            changed.push_str(&item.text);
            from = item.end;
        }
        changed.push_str(&text[from..]);
        fs::write(&file, changed)?;
    }
    Ok((details, verify))
}

fn validate(src: &Path, facts: &str, methods: &BTreeSet<String>, checks: &Recheck) -> Result<()> {
    ensure!(!candidate(facts), "unresolved trait requirement");
    let mut methods = methods.clone();
    let mut verify = checks.clone();
    for row in facts.lines() {
        if let Some(key) = row.strip_prefix("same_method_bound\t") {
            methods.remove(key);
        }
        if let Some((pos, _)) = row.strip_prefix("own_item_bound\t").and_then(|s| s.split_once('\t')) {
            verify.iterators.remove(&at(src, pos)?);
        }
        if let Some((pos, key)) = row.strip_prefix("mapped_projection\t").and_then(|s| s.split_once('\t')) {
            let (file, offset) = at(src, pos)?;
            verify.projections.remove(&(file, offset, key.to_owned()));
        }
    }
    ensure!(methods.is_empty(), "method requirement differs from the original trait");
    ensure!(verify.iterators.is_empty(), "unresolved Iterator::Item requirement");
    ensure!(verify.projections.is_empty(), "mapped AsRef no longer resolves to the selected bound");
    Ok(())
}

pub fn apply(src: &Path, id: &str, p: &Package, r: &Resolver<'_>, facts: &str) -> Result<Value> {
    let first = plan(src, facts)?;
    let (other, _) = TestScope::inspect(id, p, r, || r.discover_mode(id, p, src, !p.test))?;
    let second = plan(src, &other.context("trait bounds require both compiler configurations")?)?;
    ensure!(first.edits == second.edits, "trait bound changes under cfg(test)");
    let library = r.forward(id, p, src, false)?;
    let tests = r.forward(id, p, src, true)?;
    let before = [r.qualified_mir(id, p, src, false)?, r.qualified_mir(id, p, src, true)?];
    let (details, checks) = stage(src, first.edits)?;
    let mut after = vec![];
    let mut hashes = vec![];
    for (test, old) in [false, true].into_iter().zip(before) {
        let expected = if test == p.test { &first.methods } else { &second.methods };
        r.check_lints(id, p, src, test)?;
        validate(src, &r.discover_mode(id, p, src, test)?, expected, &checks)?;
        let now = r.qualified_mir(id, p, src, test)?;
        if old != now {
            let n = old.lines().zip(now.lines()).take_while(|(a, b)| a == b).count();
            bail!(
                "explicit bounds changed Rust MIR (test={test}, line {n}): {:?} -> {:?}",
                old.lines().nth(n),
                now.lines().nth(n)
            );
        }
        hashes.push(r.mir_digest(id, p, src, test, &now)?);
        after.push(r.forward(id, p, src, test)?);
    }
    let tracked = crate::script::check_forward_locations(&p.src, src, &library, Some(&tests), &after)?;
    Ok(json!({"rule":"explicit trait bounds","classification":"compatibility","sites":details,
        "rust_mir_sha256":hashes,"tracked_references":tracked,
        "verification":"resolved normalized supertraits and unmodified Rust MIR in library and test modes"}))
}

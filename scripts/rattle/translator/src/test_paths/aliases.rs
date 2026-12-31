//! Rust 2015 interprets ::LocalType relative to the crate. Check the
//! alias definition and its referent, neither of which needs to emit MIR.
use crate::{graph::Package, resolve::Resolver, storage::at};
use anyhow::{Context, Result, bail, ensure};
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Path, PathBuf},
};
use syn::{spanned::Spanned, visit::Visit};

type Site = (PathBuf, usize, usize);
#[derive(Default)]
struct Facts {
    targets: BTreeMap<Site, (String, String)>,
    empty: BTreeSet<Site>,
}

fn facts(src: &Path, records: &str) -> Result<Facts> {
    let site = |a: &str, b: &str| -> Result<Site> {
        let (file, lo) = at(src, a)?;
        let (other, hi) = at(src, b)?;
        ensure!(file == other && lo < hi, "invalid Rust 2015 path evidence");
        Ok((file, lo, hi))
    };
    let mut out = Facts::default();
    for line in records.lines().filter(|s| s.starts_with("local_type_alias\t") || s.starts_with("empty_glob\t")) {
        match line.split('\t').collect::<Vec<_>>().as_slice() {
            ["local_type_alias", a, b, owner, def] => ensure!(
                out.targets.insert(site(a, b)?, (owner.to_string(), def.to_string())).is_none(),
                "ambiguous alias"
            ),
            ["empty_glob", a, b] => ensure!(out.empty.insert(site(a, b)?), "ambiguous empty glob"),
            _ => bail!("malformed Rust 2015 path evidence"),
        }
    }
    Ok(out)
}

#[derive(Default)]
struct Syntax {
    aliases: BTreeSet<(usize, usize)>,
    globs: BTreeSet<(usize, usize)>,
}
impl<'a> Visit<'a> for Syntax {
    fn visit_item_type(&mut self, t: &'a syn::ItemType) {
        if let syn::Type::Path(path) = t.ty.as_ref()
            && path.qself.is_none()
            && path.path.leading_colon.is_some()
            && path.path.segments.iter().all(|s| s.arguments.is_empty())
        {
            let r = path.span().byte_range();
            self.aliases.insert((r.start, r.end));
        }
    }
    fn visit_item_use(&mut self, u: &'a syn::ItemUse) {
        if u.attrs.is_empty()
            && let syn::UseTree::Path(p) = &u.tree
            && matches!(&*p.tree, syn::UseTree::Glob(_))
        {
            let r = u.span().byte_range();
            self.globs.insert((r.start, r.end));
        }
    }
}

fn unused(site: &Site, text: &str, spans: &[Value]) -> bool {
    let (file, lo, hi) = site;
    spans.iter().any(|s| {
        s["file_name"] == json!(file)
            && s["byte_start"] == *lo
            && s["byte_end"]
                .as_u64()
                .and_then(|end| text.get(*hi..end as usize))
                .is_some_and(|tail| tail.trim().is_empty())
    })
}

pub(crate) fn apply(src: &Path, id: &str, p: &Package, r: &Resolver<'_>, records: &str) -> Result<Option<Value>> {
    ensure!(p.edition == "2015", "unexpected alias edition");
    let selected = facts(src, records)?;
    let mut aliases = BTreeSet::new();
    let mut globs = BTreeSet::new();
    let files = selected.targets.keys().chain(&selected.empty).map(|s| s.0.clone()).collect::<BTreeSet<_>>();
    for path in &files {
        let text = fs::read_to_string(path)?;
        let mut syntax = Syntax::default();
        syntax.visit_file(&syn::parse_file(&text)?);
        for (a, b) in syntax.aliases {
            let key = (path.clone(), a, b);
            if selected.targets.contains_key(&key) {
                aliases.insert(key);
            }
        }
        for (a, b) in syntax.globs {
            let key = (path.clone(), a, b);
            if selected.empty.contains(&key) {
                globs.insert(key);
            }
        }
    }
    if aliases.is_empty() {
        return Ok(None);
    }
    let alternate = facts(src, &r.discover_mode(id, p, src, !p.test)?)?;
    let modes = if p.test { [alternate, selected] } else { [selected, alternate] };
    ensure!(modes.iter().all(|m| aliases.iter().all(|s| m.targets.contains_key(s))), "alias unavailable in both modes");
    // A public glob can import nothing on the selected target. Only
    // remove it when rustc also suggests deleting the entire item in
    // both builds. Do not discard any declarations or other imports.
    if !globs.is_empty() {
        for (mode, m) in modes.iter().enumerate() {
            let spans = r.unused_imports(id, p, src, mode == 1)?;
            globs
                .retain(|s| m.empty.contains(s) && fs::read_to_string(&s.0).is_ok_and(|text| unused(s, &text, &spans)));
        }
    }
    let before = [r.qualified_mir(id, p, src, false)?, r.qualified_mir(id, p, src, true)?];
    let mut changes = vec![];
    for path in files {
        if !aliases.iter().chain(&globs).any(|s| s.0 == path) {
            continue;
        }
        let mut text = fs::read_to_string(&path)?;
        for (_, a, b) in globs.iter().filter(|s| s.0 == path) {
            let old = text.get(*a..*b).context("invalid empty import span")?;
            ensure!(old.is_ascii() && !old.contains(['\r', '\n', '\t', '/']), "complex empty import");
            changes.push(json!({"file":path.strip_prefix(src)?,"empty_import":old,"byte":a}));
            text.replace_range(*a..*b, &" ".repeat(b - a));
        }
        for (_, a, b) in aliases.iter().rev().filter(|s| s.0 == path) {
            ensure!(text.get(*a..*b).is_some_and(|s| s.starts_with("::")), "unexpected absolute type path");
            changes.push(json!({"file":path.strip_prefix(src)?,"alias":&text[*a..*b],"byte":a}));
            text.insert_str(*a, "crate");
        }
        fs::write(path, text)?;
    }
    let mut hashes = vec![];
    for (mode, m) in modes.iter().enumerate() {
        let test = mode == 1;
        r.check_lints(id, p, src, test)?;
        let after = facts(src, &r.discover_mode(id, p, src, test)?)?;
        for (n, s) in aliases.iter().enumerate() {
            let preceding = aliases.iter().take(n).filter(|t| t.0 == s.0).count();
            let shifted = (s.0.clone(), s.1 + 5 * preceding, s.2 + 5 * (preceding + 1));
            ensure!(m.targets.get(s) == after.targets.get(&shifted), "changed Rust 2015 alias target");
        }
        let mir = r.qualified_mir(id, p, src, test)?;
        ensure!(before[mode] == mir, "Rust MIR changed after qualifying a type path");
        hashes.push(r.mir_digest(id, p, src, test, &mir)?);
    }
    Ok(Some(json!({"rule":"Rust 2015 local type paths","classification":"experimental","edits":changes,
        "rust_mir_sha256":hashes,"limit":"Absolute aliases to local types only. Empty glob imports need a matching rustc deletion in the library and its tests."})))
}

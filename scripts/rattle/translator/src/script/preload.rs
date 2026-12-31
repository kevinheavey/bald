//! Rattle discovers files before expanding macros. A private item macro
//! in a sibling file can declare modules at the root of the calling crate.
//! Give the root call the literal module names. Keep each declaration,
//! predicate and module body in place.
use super::{Edits, Package, replace, templates};
use crate::{expansion::tokens, resolve::Resolver, resources::modules::unpack, storage::at};
use anyhow::{Context, Result, ensure};
use serde_json::{Value, json};
use std::{
    collections::BTreeMap,
    fs,
    ops::Range,
    path::{Path, PathBuf},
};
use syn::{Item, spanned::Spanned};

#[cfg(test)]
mod tests;

const PREFIX: &str = "__bald_module_";

struct Plan {
    name: String,
    declaration: Range<usize>,
    file: PathBuf,
    call: Range<usize>,
    args: Range<usize>,
    names: Vec<(String, usize)>,
    edits: Edits,
    change: templates::Change,
}

fn candidate(src: &Path, root: &str) -> Result<Option<Plan>> {
    if !root.contains("macro_use") {
        return Ok(None);
    }
    let Ok(syntax) = syn::parse_file(root) else { return Ok(None) };
    let mut found = None;
    for item in &syntax.items {
        let Item::Mod(m) = item else { continue };
        if m.semi.is_none()
            || !matches!(m.vis, syn::Visibility::Inherited)
            || !matches!(m.attrs.as_slice(),[attr] if attr.path().is_ident("macro_use") && matches!(attr.meta,syn::Meta::Path(_)))
        {
            continue;
        }
        let file = src.join(format!("{}.rs", m.ident));
        if !file.is_file() {
            continue;
        }
        let source = fs::read_to_string(&file)?;
        if !source.contains("macro_rules") || !source.contains("mod") {
            continue;
        }
        let Ok(imported) = syn::parse_file(&source) else { continue };
        for entry in imported.items {
            let Item::Macro(def) = entry else { continue };
            let Some((rules, args, body)) = templates::fixed_items(&def) else { continue };
            let ident = def.ident.as_ref().context("unnamed template")?;
            let name = ident.to_string();
            let mut uses = syntax.items.iter().filter_map(|i| match i {
                Item::Macro(c)
                    if c.mac.path.is_ident(ident)
                        && c.ident.is_none()
                        && c.attrs.is_empty()
                        && c.mac.tokens.is_empty()
                        && matches!(c.mac.delimiter, syn::MacroDelimiter::Paren(_)) =>
                {
                    Some(c)
                }
                _ => None,
            });
            let Some(invocation) = uses.next() else { continue };
            let mut names = vec![];
            let mut edits = vec![];
            let mut params = vec![];
            for declaration in body.items {
                let Item::Mod(item) = declaration else { continue };
                if item.semi.is_none() {
                    continue;
                }
                let span = item.ident.span().byte_range();
                let slot = format!("${}{}", PREFIX, names.len());
                names.push((item.ident.to_string(), span.start));
                params.push(format!("{slot}:ident"));
                edits.push((span, slot));
            }
            if names.is_empty() {
                continue;
            }
            ensure!(
                found.is_none() && uses.next().is_none() && !source.contains(PREFIX),
                "ambiguous module macro {name}"
            );
            edits.push((args.span().byte_range(), format!("({})", params.join(", "))));
            let mut changed = vec![];
            templates::Definitions { source: &source, changed: &mut changed }.record(&name, &rules, &edits)?;
            let declaration = def.mac.path.span().byte_range().start..ident.span().byte_range().end;
            found = Some(Plan {
                name,
                declaration,
                file: file.clone(),
                call: invocation.mac.span().byte_range(),
                args: invocation.mac.delimiter.span().join().byte_range(),
                names,
                edits,
                change: changed.pop().context("missing module macro edit")?,
            });
        }
    }
    Ok(found)
}

// Use the macro definition, call site, source token and loaded file from
// rustc. A coincidentally matching call or a changed path is insufficient.
impl Plan {
    fn inventory(&self, src: &Path, rows: &str, after: bool) -> Result<BTreeMap<String, PathBuf>> {
        let root = src.join("lib.rs");
        let mut active = BTreeMap::new();
        for row in rows.lines().filter(|s| s.starts_with("macro-module\t")) {
            let fields = row.split('\t').collect::<Vec<_>>();
            let [_, start, end, def, lo, hi, module, pos, target] = fields.as_slice() else {
                anyhow::bail!("malformed module record")
            };
            if *def != self.name {
                continue;
            }
            let name = module.to_string();
            let (file, begin) = at(src, start)?;
            let (owner, last) = at(src, end)?;
            let (source, left) = at(src, lo)?;
            let (decl, right) = at(src, hi)?;
            ensure!(
                file == root
                    && owner == root
                    && (begin..last) == self.call
                    && source == self.file
                    && decl == self.file
                    && (left..right) == self.declaration,
                "unexpected definition or caller of module macro {def}"
            );
            let (token, byte) = at(src, pos)?;
            let origin = if after { &root } else { &self.file };
            ensure!(
                token == *origin && self.names.contains(&(name.clone(), byte)),
                "module {module} did not come from the expected token"
            );
            let (path, _) = at(src, target)?;
            let path = path.strip_prefix(src)?;
            let plain = name.trim_start_matches("r#");
            ensure!(
                (path == Path::new(&format!("{plain}.rs")) || path == Path::new(plain).join("mod.rs"))
                    && active.insert(name, path.to_owned()).is_none(),
                "unexpected file for {module} or duplicate module"
            );
        }
        ensure!(!active.is_empty(), "unresolved module macro {}", self.name);
        Ok(active)
    }

    fn apply(&mut self, root: &Path, mut source: String) -> Result<()> {
        let mut text = fs::read_to_string(&self.file)?;
        replace(&mut text, std::mem::take(&mut self.edits));
        fs::write(&self.file, text)?;
        let mut args = String::from("(");
        for (name, offset) in &mut self.names {
            if args.len() > 1 {
                args.push_str(", ");
            }
            *offset = self.args.start + args.len();
            args.push_str(name);
        }
        args.push(')');
        self.call.end = self.args.start + args.len();
        source.replace_range(self.args.clone(), &args);
        fs::write(root, source)?;
        Ok(())
    }
}

pub(crate) fn stage(src: &Path, id: &str, p: &Package, r: &Resolver<'_>) -> Result<Vec<Value>> {
    let path = src.join("lib.rs");
    let source = fs::read_to_string(&path)?;
    let Some(mut plan) = candidate(src, &source)? else { return Ok(vec![]) };
    super::check_staged_locations(src, id, p, r)?;
    let mut modes = vec![];
    let mut files = BTreeMap::new();
    for (test, mode) in [(false, "library"), (true, "test")] {
        let rows = r.module_mir(id, p, src, test)?;
        files.insert(mode, plan.inventory(src, unpack(&rows)?.0, false)?);
        let expansion = r.expansion(id, p, src, test, false)?;
        let before = templates::normalized(expansion, std::slice::from_ref(&plan.change), false)?;
        modes.push((test, mode, rows, before));
    }
    plan.apply(&path, source)?;
    for (test, mode, before, expanded) in modes {
        let rows = r.module_mir(id, p, src, test)?;
        let (items, mir) = unpack(&rows)?;
        ensure!(files[mode] == plan.inventory(src, items, true)?, "loaded modules changed for {mode}");
        ensure!(unpack(&before)?.1 == mir, "module macro changes Rust MIR in {mode}");
        let expansion = r.expansion(id, p, src, test, false)?;
        let after = templates::normalized(expansion, std::slice::from_ref(&plan.change), true)?;
        ensure!(
            expanded == after || tokens(&expanded)? == tokens(&after)?,
            "module macro changes expanded Rust in {mode}"
        );
    }
    Ok(vec![json!({"kind":"module macro arguments","macro":plan.name,
        "file":plan.file.strip_prefix(src)?,"modules":files,
        "arguments":plan.names.iter().map(|(n,_)|n).collect::<Vec<_>>()})])
}

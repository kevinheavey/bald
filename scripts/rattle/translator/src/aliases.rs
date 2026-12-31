//! Keep Cargo names at their original edges until the last Rust check.
//! Rattle accepts an explicit crate at the root of the consumer, including
//! nested paths and absolute paths. Never rename the dependency itself.
use crate::{
    graph::{Package, ident},
    reports::digest_bytes,
    resolve::Resolver,
};
use anyhow::{Context, Result, ensure};
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    ops::Range,
    path::Path,
};
use syn::{Item, UseTree, Visibility, spanned::Spanned};

#[cfg(test)]
mod tests;

struct Declaration {
    target: String,
    alias: String,
    public: Option<Range<usize>>,
}
impl Declaration {
    fn original(&self) -> String {
        format!("pub use {};", self.alias)
    }
    fn explicit(&self) -> String {
        let visibility = if self.public.is_some() { "pub " } else { "" };
        format!("{visibility}extern crate {} as {};", self.target, self.alias)
    }
}

fn plan(input: &str, id: &str, p: &Package) -> Result<Vec<Declaration>> {
    ensure!(matches!(p.edition.as_str(), "2018" | "2021" | "2024"), "unsupported dependency alias edition");
    let syntax = syn::parse_file(input).context("parsing dependency aliases")?;
    let mut taken = p.deps.iter().map(|name| ident(name)).collect::<BTreeSet<_>>();
    taken.insert(id.to_owned());
    taken.extend(p.procedures.keys().cloned());
    let mut declarations = vec![];
    for (dep, alias) in &p.aliases {
        let target = ident(dep);
        ensure!(
            p.deps.contains(dep) && !p.test_deps.contains(dep) && taken.insert(alias.clone()),
            "conflicting dependency alias {alias}"
        );
        for name in [&target, alias] {
            ensure!(
                !matches!(name.as_str(), "std" | "core" | "alloc" | "proc_macro" | "test")
                    && !name.starts_with("rt_")
                    && !name.starts_with("r#")
                    && syn::parse_str::<syn::Ident>(name).is_ok_and(|n| n == name.as_str()),
                "unsupported dependency name {name}"
            );
        }
        let mut public = None;
        for item in &syntax.items {
            let Item::Use(import) = item else { continue };
            let UseTree::Name(name) = &import.tree else { continue };
            if name.ident != alias.as_str() {
                continue;
            }
            let range = import.span().byte_range();
            ensure!(
                public.is_none()
                    && import.attrs.is_empty()
                    && matches!(import.vis, Visibility::Public(_))
                    && import.leading_colon.is_none()
                    && input.get(range.clone()) == Some(&format!("pub use {alias};")),
                "expected one unconditional public dependency re-export of {alias}"
            );
            public = Some(range);
        }
        declarations.push(Declaration { target, alias: alias.clone(), public });
    }
    ensure!(!declarations.is_empty(), "no aliases");
    Ok(declarations)
}

fn render(mut input: String, decls: &[Declaration]) -> String {
    let mut edits = decls.iter().filter_map(|d| d.public.clone().map(|span| (span, d.explicit()))).collect::<Vec<_>>();
    edits.sort_by_key(|(span, _)| std::cmp::Reverse(span.start));
    for (range, text) in edits {
        input.replace_range(range, &text);
    }
    for d in decls.iter().filter(|d| d.public.is_none()) {
        if !input.ends_with('\n') {
            input.push('\n');
        }
        input.push_str(&d.explicit());
        input.push('\n');
    }
    input
}

// Compare the whole printed expansion. A comment, literal or nested
// expansion containing the same declaration cannot serve as a second match.
fn restore(mut after: String, decls: &[Declaration]) -> Result<String> {
    for d in decls {
        let line = format!("{}\n", d.explicit());
        let mut matches = after.match_indices(&line).filter(|(i, _)| *i == 0 || after.as_bytes()[i - 1] == b'\n');
        let (start, _) = matches.next().context("missing expanded external declaration")?;
        ensure!(matches.next().is_none(), "ambiguous expanded external declaration");
        let original = if d.public.is_some() { format!("{}\n", d.original()) } else { String::new() };
        after.replace_range(start..start + line.len(), &original);
    }
    Ok(after)
}

fn bindings(raw: &str, decls: &[Declaration], after: bool) -> Result<String> {
    let mut rows = raw
        .strip_suffix("bindings-complete\n")
        .context("incomplete dependency binding inventory")?
        .lines()
        .collect::<Vec<_>>();
    for d in decls {
        let prefix = format!("dependency\t{}\t", d.target);
        let mut providers = rows.iter().filter_map(|r| r.strip_prefix(&prefix));
        let key = providers.next().context("missing resolved dependency")?;
        ensure!(providers.next().is_none() && !key.is_empty(), "ambiguous external crate {}", d.target);
        let visibility = if d.public.is_some() { "pub" } else { "crate" };
        let expected = format!("root\t{}\t{visibility}\t{}\t{key}", d.alias, d.target);
        let edge = format!("root\t{}\t", d.alias);
        let found = rows.iter().copied().filter(|r| r.starts_with(&edge)).collect::<Vec<_>>();
        if d.public.is_some() || after {
            ensure!(found == [expected.as_str()], "wrong dependency root or visibility for {}", d.alias);
            if d.public.is_none() {
                rows.retain(|r| *r != expected);
            }
        } else {
            ensure!(found.is_empty(), "existing root shadows dependency {}", d.alias);
        }
    }
    Ok(rows.join("\n"))
}

struct Snapshot {
    expansion: String,
    namespaces: String,
    mir: String,
    inputs: BTreeSet<String>,
}
pub fn apply(src: &Path, id: &str, p: &Package, resolver: &Resolver<'_>) -> Result<Value> {
    let file = src.join("lib.rs");
    let input = fs::read_to_string(&file)?;
    let decls = plan(&input, id, p)?;
    let inspect = |unit: &Package, test: bool, after: bool| -> Result<Snapshot> {
        let expansion = resolver.alias_expansion(id, unit, src, test)?;
        let raw = resolver.alias_bindings(id, unit, src, test)?;
        let namespaces = bindings(&raw, &decls, after)?;
        let mir = resolver.staged_mir(id, unit, src, test)?;
        let inputs = resolver.staged_inputs(id, unit, src, test)?;
        Ok(Snapshot { expansion, namespaces, mir, inputs })
    };
    let before = [inspect(p, false, false)?, inspect(p, true, false)?];
    let mut canonical = p.clone();
    canonical.aliases.clear();
    let mut checks = BTreeMap::new();
    fs::write(&file, render(input, &decls))?;
    for (test, original) in [false, true].into_iter().zip(before) {
        let current = inspect(&canonical, test, true)?;
        ensure!(original.expansion == restore(current.expansion, &decls)?, "alias changed Rust expansion");
        ensure!(original.inputs == current.inputs, "alias changed Rust inputs");
        ensure!(original.namespaces == current.namespaces, "alias changed resolved module members");
        ensure!(original.mir == current.mir, "alias changed qualified Rust MIR");
        checks.insert(
            if test { "test" } else { "library" },
            json!({
                "mir_sha256":resolver.staged_mir_digest(id,&canonical,src,test,&current.mir)?,
                "namespaces_sha256":digest_bytes(current.namespaces.as_bytes()),
                "input_count":current.inputs.len()
            }),
        );
    }
    let declarations = decls
        .iter()
        .map(|d| json!({"target":d.target,"alias":d.alias,"reexport":d.public.is_some()}))
        .collect::<Vec<_>>();
    Ok(json!({"rule":"dependency aliases","declarations":declarations,"checked":checks}))
}

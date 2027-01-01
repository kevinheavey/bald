//! Redirect explicit standard allocator imports through one shared crate.
//! System and Global are different even if an application currently uses
//! the system allocator. Never replace one with the other.
use crate::{graph::Package, reports::digest_bytes, resolve::Resolver};
use anyhow::{Context, Result, bail, ensure};
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Path, PathBuf},
};
use syn::{UseTree, visit::Visit};

mod native;
pub(crate) fn standard_library(root: &Path) -> Result<String> {
    Ok(native::publish(root)?.0)
}
#[cfg(test)]
mod tests;

pub const NAME: &str = "rt_system";
pub const MANIFEST: &str = "system-dependency.json";
const REFERENCE: &str = "pub use ::std::alloc::{GlobalAlloc, Layout, LayoutError, System};\n";

type Imports = BTreeMap<PathBuf, BTreeMap<usize, BTreeSet<String>>>;

#[derive(Default, Eq, PartialEq)]
struct Selection {
    imports: Imports,
    implementations: BTreeSet<(PathBuf, usize)>,
}

fn select(src: &Path, facts: &str) -> Result<Selection> {
    let mut result = Selection::default();
    let mut complete = false;
    for row in facts.lines().filter(|s| s.starts_with("system_")) {
        ensure!(!complete, "extra allocator inventory");
        let fields = row.split('\t').collect::<Vec<_>>();
        match fields.as_slice() {
            ["system_installed"] => bail!("global allocator installation requires a native allocator integration"),
            ["system_import", location, name @ ("System" | "GlobalAlloc")] => {
                let (file, start) = crate::storage::at(src, location)?;
                result.imports.entry(file).or_default().entry(start).or_default().insert(name.to_string());
            }
            ["system_impl", location, methods] => {
                ensure!(
                    *methods == "alloc,alloc_zeroed,dealloc,realloc",
                    "implicit GlobalAlloc defaults at {location}"
                );
                let (file, start) = crate::storage::at(src, location)?;
                result.implementations.insert((file.strip_prefix(src)?.into(), start));
            }
            ["system_complete"] => complete = true,
            _ => bail!("invalid allocator inventory"),
        }
    }
    ensure!(complete, "incomplete allocator inventory");
    Ok(result)
}

pub fn candidate(src: &Path, facts: &str) -> Result<bool> {
    if !facts.lines().any(|s| s.starts_with("system_")) {
        return Ok(false);
    }
    Ok(!select(src, facts)?.imports.is_empty())
}

#[derive(Default)]
struct Uses<'a>(BTreeMap<usize, &'a syn::ItemUse>);
impl<'a> Visit<'a> for Uses<'a> {
    fn visit_item_use(&mut self, item: &'a syn::ItemUse) {
        let first = match &item.vis {
            syn::Visibility::Inherited => item.use_token.span,
            syn::Visibility::Public(v) => v.span,
            syn::Visibility::Restricted(v) => v.pub_token.span,
        };
        self.0.insert(first.byte_range().start, item);
    }
}

fn bindings(tree: &UseTree, found: &mut BTreeSet<String>) -> Result<()> {
    let name = match tree {
        UseTree::Name(n) => &n.ident,
        UseTree::Rename(n) => &n.ident,
        UseTree::Group(g) => {
            for item in &g.items {
                bindings(item, found)?;
            }
            return Ok(());
        }
        _ => bail!("expected named allocator imports"),
    };
    match name.to_string().as_str() {
        "System" | "GlobalAlloc" => {
            found.insert(name.to_string());
        }
        "Layout" | "LayoutError" => (),
        _ => bail!("unsupported mixed allocator binding {name}"),
    }
    Ok(())
}

fn rewrite(src: &Path, imports: Imports) -> Result<Vec<Value>> {
    let mut edits = vec![];
    for (path, sites) in imports {
        let mut code = fs::read_to_string(&path)?;
        let syntax = syn::parse_file(&code)?;
        let mut uses = Uses::default();
        uses.visit_file(&syntax);
        for (start, expected) in sites.into_iter().rev() {
            let item = uses.0.get(&start).context("allocator imports must be direct")?;
            let UseTree::Path(krate) = &item.tree else { bail!("expected a standard allocator import") };
            let UseTree::Path(alloc) = &*krate.tree else { bail!("expected an explicit allocator path") };
            let mut names = BTreeSet::new();
            bindings(&alloc.tree, &mut names)?;
            ensure!(names == expected, "inconsistent standard allocator bindings");
            let range = krate.ident.span().byte_range().start..alloc.ident.span().byte_range().end;
            let original = code.get(range.clone()).context("invalid allocator import range")?;
            ensure!(matches!(original, "std::alloc" | "core::alloc"), "indirect allocator binding");
            edits.push(json!({"file":path.strip_prefix(src)?,"byte":start,"items":names,"prefix":original}));
            code.replace_range(range.clone(), &format!("{NAME:width$}", width = range.len()));
        }
        fs::write(path, code)?;
    }
    Ok(edits)
}

pub fn apply(root: &Path, src: &Path, id: &str, p: &Package, r: &Resolver<'_>) -> Result<(String, Value)> {
    ensure!(p.edition != "2015", "allocator imports require an extern prelude");
    let inventory = |test| select(src, &r.discover_mode(id, p, src, test)?);
    let selection = inventory(false)?;
    ensure!(
        !selection.imports.is_empty() && selection == inventory(true)?,
        "allocator bindings differ under cfg(test)"
    );
    let changes = r.check_facade(id, p, src, (NAME, REFERENCE), || rewrite(src, selection.imports))?;
    let (library, archive) = native::publish(root)?;
    let edit = json!({
        "rule":"system allocator bindings","classification":"foreign","library":library,
        "fixed_width":true,"imports":changes,"explicit_implementations":selection.implementations,
        "rust_facade_sha256":digest_bytes(REFERENCE.as_bytes()),"archive":archive,
        "verification":"Qualified MIR under Rust in library and test modes. Native calls require a separate ABI and contract review.",
        "limit":"System only. No default methods, automatic global allocator installation, or assumed foreign contracts.",
    });
    crate::save_json(&src.parent().unwrap().join(MANIFEST), &edit)?;
    Ok((library, edit))
}

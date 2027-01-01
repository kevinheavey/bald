//! Closed-application experiments. Never feed a reduced API to normal generation.
mod anchors;
pub(crate) mod client;
#[cfg(test)]
mod environment;
pub(crate) mod focus;
mod impl_ids;
mod layout;
mod lint;
mod manifest;
mod markers;
mod owned;
mod platform;
mod prefetch;
mod streams;
mod trait_layout;
mod unwind;
mod volatile;
mod widths;
use crate::graph::{self, Graph, ident};
use anyhow::{Context, Result, bail, ensure};
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    io::{BufRead, BufReader},
    ops::Range,
    path::{Path, PathBuf},
    process::Command,
};
use syn::{Type, spanned::Spanned, visit::Visit};

#[derive(Default)]
struct Candidates(Vec<(Range<usize>, &'static str)>);
#[derive(Default)]
struct Union(bool);
impl<'a> Visit<'a> for Union {
    fn visit_item_union(&mut self, _: &syn::ItemUnion) {
        self.0 = true
    }
}
fn unsized_trait(path: &syn::Path) -> bool {
    let Some(segment) = path.segments.last() else { return false };
    let syn::PathArguments::AngleBracketed(args) = &segment.arguments else { return false };
    args.args.iter().any(|a| matches!(a,syn::GenericArgument::Type(t) if unsized_arg(t)))
}
fn unsized_arg(t: &Type) -> bool {
    matches!(t, Type::Slice(_) | Type::TraitObject(_)) || matches!(t,Type::Path(p) if p.path.is_ident("str"))
}
// Imported names only nominate a module for a closed-application check.
// Neither privacy nor cfg makes a trait implementation private to the module.
fn platform_extension(module: &syn::ItemMod) -> bool {
    use syn::{Item, UseTree, Visibility};
    fn imports(tree: &UseTree, path: &mut Vec<String>, traits: &mut BTreeSet<String>) -> bool {
        match tree {
            UseTree::Path(p) => {
                path.push(p.ident.to_string());
                let valid = imports(&p.tree, path, traits);
                path.pop();
                valid
            }
            UseTree::Group(g) => g.items.iter().all(|t| imports(t, path, traits)),
            UseTree::Name(n) if path.starts_with(&["std".into(), "os".into(), "unix".into()]) => {
                traits.insert(n.ident.to_string());
                true
            }
            UseTree::Name(_) => path.first().is_some_and(|s| s == "super"),
            UseTree::Glob(_) | UseTree::Rename(_) => false,
        }
    }
    let Some((_, items)) = &module.content else { return false };
    if !matches!(module.vis, Visibility::Inherited) || module.unsafety.is_some() {
        return false;
    }
    let mut unix = false;
    for attr in &module.attrs {
        if attr.path().is_ident("cfg") && attr.parse_args::<syn::Ident>().is_ok_and(|id| id == "unix") {
            unix = true;
        } else if !attr.path().is_ident("doc") {
            return false;
        }
    }
    if !unix {
        return false;
    }
    let mut traits = BTreeSet::new();
    let mut implementations = vec![];
    for item in items {
        match item {
            Item::Use(u)
                if u.attrs.is_empty()
                    && matches!(u.vis, Visibility::Inherited)
                    && imports(&u.tree, &mut vec![], &mut traits) => {}
            Item::Impl(i) => implementations.push(i),
            _ => return false,
        }
    }
    !implementations.is_empty()
        && implementations.iter().all(|i| {
            let Some((None, path, _)) = &i.trait_ else { return false };
            path.get_ident().is_some_and(|name| traits.contains(&name.to_string()))
                && i.attrs.is_empty()
                && i.unsafety.is_none()
                && i.defaultness.is_none()
                && i.generics.type_params().next().is_some()
                && !i.items.is_empty()
                && i.items.iter().all(|item| {
                    matches!(item, syn::ImplItem::Fn(f)
                if f.attrs.is_empty() && f.sig.receiver().is_some() && f.sig.abi.is_none()
                    && f.sig.unsafety.is_none() && f.defaultness.is_none())
                })
        })
}

const SLICE: &str = "slice implementation with associated type";

fn layout_call(expr: &syn::Expr) -> Option<(&syn::Ident, &Type)> {
    let syn::Expr::Call(call) = expr else { return None };
    let syn::Expr::Path(f) = call.func.as_ref() else { return None };
    let method = f.path.segments.last()?;
    let syn::PathArguments::AngleBracketed(args) = &method.arguments else { return None };
    let syn::GenericArgument::Type(ty) = args.args.first()? else { return None };
    (f.qself.is_none()
        && call.args.is_empty()
        && args.args.len() == 1
        && (method.ident == "align_of" || method.ident == "size_of"))
        .then_some((&method.ident, ty))
}

fn slice_impl(i: &syn::ItemImpl) -> bool {
    // Only a plain generic slice impl. Layout constants are checked
    // against the actual core definitions again in plan().
    use syn::ImplItem;
    let docs = |attrs: &[syn::Attribute]| attrs.iter().all(|a| a.path().is_ident("doc"));
    if !matches!(&*i.self_ty, Type::Slice(_))
        || i.defaultness.is_some()
        || !docs(&i.attrs)
        || !i.items.iter().any(|it| matches!(it, ImplItem::Type(_)))
    {
        return false;
    }
    i.items.iter().all(|item| match item {
        ImplItem::Fn(f) => {
            f.sig.constness.is_none()
                && f.sig.abi.is_none()
                && f.defaultness.is_none()
                && f.attrs.iter().all(|a| a.path().is_ident("doc") || a.path().is_ident("inline"))
        }
        ImplItem::Type(t) => t.defaultness.is_none() && docs(&t.attrs) && matches!(t.ty, Type::Path(_)),
        ImplItem::Const(c) => {
            c.defaultness.is_none()
                && docs(&c.attrs)
                && matches!(&c.ty,Type::Path(p) if p.path.is_ident("usize"))
                && matches!(layout_call(&c.expr), Some((_, Type::Path(_))))
        }
        _ => false,
    })
}

const UNWIND: &str = "generic panic-catching function";
const MUTATE_ENV: &str = "unused process environment mutation";
const POINTER_DEFAULT: &str = "unused trait default querying pointer layout";
const DEBUG: &str = "standalone Debug derive";
const CONSTRUCTOR: &str = "trait constructor for a type with an unsized argument";

// A generic constructor can require raw unsized storage even if every
// live construction uses a different path. Nominate just an isolated,
// zero-argument constructor. The ordinary whole-program checks decide
// whether the impl and all its bodies really can be omitted.
fn unsized_constructor(i: &syn::ItemImpl) -> bool {
    let Type::Path(ty) = i.self_ty.as_ref() else { return false };
    let [syn::ImplItem::Fn(f)] = i.items.as_slice() else { return false };
    ty.qself.is_none()
        && unsized_trait(&ty.path)
        && i.defaultness.is_none()
        && i.attrs.iter().all(|a| a.path().is_ident("doc"))
        && f.defaultness.is_none()
        && f.attrs.iter().all(|a| a.path().is_ident("doc") || a.path().is_ident("inline"))
        && f.sig.inputs.is_empty()
        && f.sig.generics.params.is_empty()
        && f.sig.constness.is_none()
        && f.sig.abi.is_none()
        && f.sig.asyncness.is_none()
        && f.sig.unsafety.is_none()
        && matches!(&f.sig.output,syn::ReturnType::Type(_,t)
            if matches!(t.as_ref(),Type::Path(path) if path.path.is_ident("Self")))
}

impl<'a> Visit<'a> for Candidates {
    fn visit_trait_item_fn(&mut self, f: &'a syn::TraitItemFn) {
        if f.default.is_some()
            && f.sig.generics.params.is_empty()
            && f.attrs
                .iter()
                .all(|a| a.path().is_ident("doc") || a.path().is_ident("inline") || a.path().is_ident("cfg"))
            && matches!((&f.sig.output, f.sig.inputs.first()),
                (syn::ReturnType::Type(_,t), Some(syn::FnArg::Typed(p)))
                if matches!((&**t,&*p.ty),(Type::Reference(_),Type::Reference(_)) | (Type::Path(_),Type::Path(_))))
        {
            self.0.push((f.span().byte_range(), POINTER_DEFAULT));
        }
    }
    fn visit_item_fn(&mut self, f: &'a syn::ItemFn) {
        // A linked Rattle image sees a startup copy of the environment.
        // Calling libc would silently disagree with later reads. Nominate
        // only single-call unsafe wrappers for closed-program elimination.
        // The actual std target and all uses are checked in plan().
        if f.sig.unsafety.is_some()
            && f.sig.abi.is_none()
            && f.sig.constness.is_none()
            && f.sig.asyncness.is_none()
            && f.sig.generics.params.is_empty()
            && f.attrs.iter().all(|a| a.path().is_ident("doc") || a.path().is_ident("inline"))
            && let [syn::Stmt::Expr(syn::Expr::Unsafe(body), _)] = f.block.stmts.as_slice()
            && let [syn::Stmt::Expr(syn::Expr::Call(call), _)] = body.block.stmts.as_slice()
            && matches!(&*call.func, syn::Expr::Path(_))
        {
            self.0.push((f.span().byte_range(), MUTATE_ENV));
        }
        if f.sig.generics.type_params().next().is_some()
            && f.sig.abi.is_none()
            && f.sig.unsafety.is_none()
            && f.sig.constness.is_none()
            && f.attrs.iter().all(|a| a.path().is_ident("doc"))
        {
            self.0.push((f.span().byte_range(), UNWIND));
        }
    }
    fn visit_item_struct(&mut self, i: &'a syn::ItemStruct) {
        for attr in &i.attrs {
            if attr.path().is_ident("derive") && attr.parse_args::<syn::Ident>().is_ok_and(|id| id == "Debug") {
                self.0.push((attr.span().byte_range(), DEBUG));
            }
        }
    }

    fn visit_item_mod(&mut self, module: &'a syn::ItemMod) {
        if platform_extension(module) {
            self.0.push((module.span().byte_range(), "private Unix extension implementations"));
        } else {
            syn::visit::visit_item_mod(self, module);
        }
    }

    fn visit_item_impl(&mut self, i: &syn::ItemImpl) {
        if i.generics.type_params().next().is_none() || i.unsafety.is_some() {
            return;
        }
        if let Some((None, path, _)) = &i.trait_ {
            if slice_impl(i) {
                self.0.push((i.span().byte_range(), SLICE));
            } else if unsized_constructor(i) {
                self.0.push((i.span().byte_range(), CONSTRUCTOR));
            } else if i.items.iter().all(|item| matches!(item, syn::ImplItem::Fn(_))) && unsized_trait(path) {
                self.0.push((i.span().byte_range(), "unsized trait argument"));
            }
        } else if i.trait_.is_none() {
            for item in &i.items {
                let syn::ImplItem::Fn(f) = item else { continue };
                if f.sig.abi.is_some()
                    || f.attrs
                        .iter()
                        .any(|a| !["doc", "inline", "must_use", "cfg"].iter().any(|n| a.path().is_ident(n)))
                {
                    continue;
                }
                let mut found = Union::default();
                found.visit_block(&f.block);
                if found.0 {
                    self.0.push((f.span().byte_range(), "method containing a union"))
                }
            }
        }
    }
    fn visit_item_macro(&mut self, i: &syn::ItemMacro) {
        if i.ident.is_some() || !i.attrs.is_empty() {
            return;
        }
        let parsed = i.mac.parse_body_with(|p: syn::parse::ParseStream| {
            let t: Type = p.parse()?;
            let _: Option<syn::Token![,]> = p.parse()?;
            Ok(t)
        });
        if parsed.as_ref().is_ok_and(unsized_arg) {
            self.0.push((i.span().byte_range(), "unsized macro argument"))
        }
    }
    // Never blank a statement or local item inside an enclosing function.
    fn visit_block(&mut self, _: &syn::Block) {}
}

#[derive(Default)]
struct Evidence {
    defs: BTreeMap<String, Vec<(usize, String)>>,
    instances: BTreeSet<String>,
    mono_records: usize,
    concrete: BTreeSet<String>,
    catches: BTreeSet<String>,
    volatile: BTreeSet<String>,
    calls: BTreeMap<String, Vec<(String, String)>>,
    by_definition: BTreeMap<String, BTreeSet<String>>,
    references: BTreeMap<String, BTreeSet<String>>,
    // Direct expression references from other units, including references
    // in uninstantiated bodies. Never use this inventory as a removal rule.
    consumers: BTreeMap<String, BTreeSet<String>>,
    // Definitions from this crate instantiated by each compilation unit.
    // A library can emit items that no consumer calls, even in release.
    emitted: BTreeMap<String, BTreeMap<String, BTreeSet<String>>>,
    used: BTreeSet<String>,
}
fn location(pos: &str) -> Option<(&str, usize)> {
    let (path, byte) = pos.rsplit_once(':')?;
    Some((path, byte.parse().ok()?))
}
fn records(dir: &Path) -> Result<BTreeSet<PathBuf>> {
    let mut names = BTreeSet::new();
    for e in fs::read_dir(dir)? {
        let p = e?.path();
        if p.extension().is_some_and(|x| x == "reach") {
            names.insert(PathBuf::from(p.file_name().unwrap()));
        }
    }
    ensure!(!names.is_empty(), "no target units captured");
    Ok(names)
}

// Only the private whole-application captures outlive the comparison by a
// substantial amount. They can be larger than the rest of Cargo's output.
// Release exactly those completed unit streams, never build scripts,
// projections, metadata or the paths that an inventory command publishes.
fn release_records(dir: &Path, units: &Value) -> Result<()> {
    let expected = units
        .as_object()
        .context("missing units")?
        .keys()
        .map(|name| PathBuf::from(format!("{name}.reach")))
        .collect::<BTreeSet<_>>();
    ensure!(records(dir)? == expected, "unexpected set of traces before release");
    let mut files = Vec::new();
    for name in expected {
        let path = dir.join(&name);
        ensure!(path.parent() == Some(dir) && !path.is_symlink() && path.is_file(), "unexpected private trace");
        files.push(path);
    }
    for file in files {
        fs::remove_file(file)?;
    }
    Ok(())
}
// rustc prints different paths for the same item inside and outside
// its defining crate (for example, after a re-export). Join only on
// the stable identifier. Keep the display path in reports and diffs.
fn definition(name: &str) -> Result<&str> {
    let (_, rest) = name.split_once(':').context("missing defining crate")?;
    let (hash, _) = rest.split_once(':').context("missing definition hash")?;
    ensure!(hash.starts_with("DefPathHash(") && hash.ends_with(')'), "invalid definition hash");
    Ok(hash)
}

fn read(dir: &Path, targets: &[String]) -> Result<BTreeMap<String, Evidence>> {
    read_units(dir, targets, records(dir)?)
}
fn read_units(
    dir: &Path,
    targets: &[String],
    files: impl IntoIterator<Item = PathBuf>,
) -> Result<BTreeMap<String, Evidence>> {
    read_observed(dir, targets, files, &mut unwind::Uses::default())
}
fn read_observed(
    dir: &Path,
    targets: &[String],
    files: impl IntoIterator<Item = PathBuf>,
    unwind: &mut unwind::Uses,
) -> Result<BTreeMap<String, Evidence>> {
    let mut by_name = targets.iter().map(|t| (ident(t), Evidence::default())).collect::<BTreeMap<_, _>>();
    for file in files {
        let unit = file.file_stem().unwrap().to_str().unwrap();
        let mut panic_defs = unwind::Definitions::default();
        for line in streams::reader(&dir.join(&file))?.lines() {
            let line = line?;
            let mut fields = line.split('\t');
            match fields.next() {
                Some("U") => {}
                Some("D") => {
                    if let Some(data) = by_name.get_mut(unit)
                        && let Some((path, byte)) = fields.next().and_then(location)
                    {
                        data.defs
                            .entry(path.into())
                            .or_default()
                            .push((byte, fields.next().context("missing owner")?.into()));
                    }
                }
                Some(kind @ ("M" | "R")) => {
                    let name = fields.nth(if kind == "M" { 0 } else { 3 }).context("missing target")?;
                    if kind == "R"
                        && let Some(data) = by_name.get_mut(unit)
                    {
                        let owner = line.split('\t').nth(2).context("missing reference owner")?;
                        data.calls
                            .entry(owner.into())
                            .or_default()
                            .push((name.into(), fields.next().unwrap_or_default().into()));
                    }
                    if kind == "R"
                        && name.starts_with("core:")
                        && name.ends_with(":core::ptr::read_volatile")
                        && let Some(data) = by_name.get_mut(unit)
                    {
                        data.volatile.insert(line.split('\t').nth(2).context("missing volatile owner")?.into());
                    }
                    if kind == "R"
                        && name.starts_with("std:")
                        && (name.ends_with(":std::panic::catch_unwind") || name.ends_with(":std::panic::resume_unwind"))
                        && panic_defs.standard(dir, unit, name)?
                    {
                        unwind.record(unit, &line);
                        if name.ends_with(":std::panic::catch_unwind")
                            && let Some(data) = by_name.get_mut(unit)
                        {
                            data.catches.insert(line.split('\t').nth(2).context("missing call owner")?.into());
                        }
                    }
                    if let Some((k, _)) = name.split_once(':')
                        && let Some(data) = by_name.get_mut(k)
                    {
                        if kind == "M" {
                            let pos = fields.next().context("missing instance source")?;
                            data.mono_records += 1;
                            let instance = fields.next().context("missing concrete instance")?;
                            data.concrete.insert(instance.into());
                            data.by_definition.entry(definition(name)?.into()).or_default().insert(instance.into());
                            data.emitted
                                .entry(unit.into())
                                .or_default()
                                .entry(name.into())
                                .or_default()
                                .insert(instance.into());
                            data.used.insert(pos.into());
                            data.instances.insert(definition(name)?.into());
                        } else {
                            if k != unit {
                                data.consumers.entry(unit.into()).or_default().insert(name.into());
                            }
                            data.references
                                .entry(definition(name)?.into())
                                .or_default()
                                .insert(line.split('\t').nth(1).unwrap().into());
                        }
                    }
                }
                _ => bail!("invalid trace in {}", file.display()),
            }
        }
    }
    Ok(by_name)
}

#[derive(Debug, Clone)]
struct Cut {
    path: PathBuf,
    range: Range<usize>,
    owners: Vec<String>,
    reason: &'static str,
}
fn debug_owner(owners: &[String]) -> bool {
    matches!(owners, [owner] if [" as core::fmt::Debug>::fmt", " as std::fmt::Debug>::fmt"]
        .iter().any(|suffix| owner.ends_with(suffix)))
}
fn plan(src: &Path, data: &Evidence) -> Result<Vec<Cut>> {
    let mut cuts = vec![];
    for (path, defs) in &data.defs {
        let file = Path::new(path);
        if !file.starts_with(src) {
            continue;
        }
        ensure!(file.canonicalize()?.starts_with(src.canonicalize()?), "source escapes crate");
        let text = fs::read_to_string(file)?;
        // syn's byte ranges and rustc's original_relative_byte_pos both
        // include CRLF. parse_file strips a byte order mark before parsing.
        ensure!(!text.starts_with('\u{feff}'), "byte order mark in {path}");
        let mut candidates = Candidates::default();
        candidates.visit_file(&syn::parse_file(&text).with_context(|| path.clone())?);
        for (range, reason) in candidates.0 {
            let mut owners = vec![];
            let mut blocked = false;
            for (byte, owner) in defs.iter().filter(|(byte, _)| range.contains(byte)) {
                let hash = definition(owner)?;
                if data.used.contains(&format!("{path}:{byte}"))
                    || data.instances.contains(hash)
                    || data.references.get(hash).is_some_and(|from| {
                        from.iter().any(|p| !matches!(location(p),Some((f,b)) if f==path && range.contains(&b)))
                    })
                {
                    blocked = true;
                }
                owners.push(owner.clone());
            }
            if owners.is_empty() || blocked {
                continue;
            }
            if reason == POINTER_DEFAULT && !markers::queries_self_pointer(data, &owners) {
                continue;
            }
            if reason == SLICE {
                let item: syn::ItemImpl = syn::parse_str(&text[range.clone()])?;
                let mut valid = true;
                for item in &item.items {
                    if let syn::ImplItem::Const(c) = item {
                        let (name, _) = layout_call(&c.expr).context("unrecognized layout constant")?;
                        let defs = owners.iter().filter(|n| n.ends_with(&format!("::{}", c.ident))).collect::<Vec<_>>();
                        if !matches!(defs.as_slice(), [owner] if matches!(data.calls.get(*owner).map(Vec::as_slice),
                            Some([(target,_)]) if target.starts_with("core:") && ["core","std"].iter().any(|k|target.ends_with(&format!(":{k}::mem::{name}")))))
                        {
                            valid = false;
                        }
                    }
                }
                if !valid {
                    continue;
                }
            }
            if reason == UNWIND && !owners.iter().any(|owner| data.catches.contains(owner)) {
                continue;
            }
            if reason == MUTATE_ENV
                && !matches!(owners.as_slice(), [owner] if data.calls.get(owner).is_some_and(|calls|
                    calls.iter().any(|(target, _)| target.starts_with("std:")
                        && (target.ends_with(":std::env::remove_var") || target.ends_with(":std::env::set_var")))))
            {
                continue;
            }
            if reason == DEBUG && !debug_owner(&owners) {
                continue;
            }
            if reason == "unsized macro argument" && !owners.iter().all(|n| n.contains(" as ") && n.contains(">::")) {
                continue;
            }
            cuts.push(Cut { path: file.to_owned(), range, owners, reason });
        }
    }
    Ok(cuts)
}
fn overlay(dir: &Path, cuts: &[Cut]) -> Result<()> {
    let mut files = BTreeMap::new();
    for cut in cuts {
        if !files.contains_key(&cut.path) {
            files.insert(cut.path.clone(), fs::read(&cut.path)?);
        }
        let bytes = files.get_mut(&cut.path).unwrap();
        for b in &mut bytes[cut.range.clone()] {
            if !matches!(*b, b'\r' | b'\n') {
                *b = b' ';
            }
        }
    }
    for (path, bytes) in files {
        let dest = dir.join("overlay").join(path.canonicalize()?.strip_prefix("/")?);
        fs::create_dir_all(dest.parent().unwrap())?;
        fs::write(dest, bytes)?;
    }
    Ok(())
}

// Compare each capture independently against Cargo. Equality between
// two incomplete trace sets is insufficient.
fn expected(repo: &Path, app: &str, flags: &[String]) -> Result<BTreeMap<String, Value>> {
    let out = Command::new("cargo")
        .current_dir(repo)
        .env("RUSTC_BOOTSTRAP", "1")
        .env("CARGO_INCREMENTAL", "0")
        .args(["check", "--locked", "-Z", "unstable-options", "--unit-graph", "--target", graph::TARGET, "-p", app])
        .args(flags)
        .output()?;
    ensure!(out.status.success(), "reach unit graph: {}", String::from_utf8_lossy(&out.stderr));
    let data: Value = serde_json::from_slice(&out.stdout)?;
    ensure!(data["version"] == 1, "unknown reach unit graph");
    let mut expected = BTreeMap::new();
    let all = data["units"].as_array().context("missing Cargo units")?;
    for unit in all {
        if unit["platform"] != graph::TARGET || unit["mode"] == "run-custom-build" {
            continue;
        }
        let name = ident(unit["target"]["name"].as_str().context("missing target name")?);
        ensure!(
            unit["mode"] == "check" && matches!(unit["target"]["kind"][0].as_str(), Some("bin" | "lib")),
            "unsupported target unit {name}"
        );
        let mut aliases = BTreeMap::new();
        for edge in unit["dependencies"].as_array().context("missing check dependencies")? {
            let child = all
                .get(edge["index"].as_u64().context("missing check dependency index")? as usize)
                .context("invalid check dependency index")?;
            if child["platform"] != graph::TARGET || child["target"]["kind"][0] != "lib" {
                continue;
            }
            let dep = ident(child["target"]["name"].as_str().context("missing dependency name")?);
            let alias = edge["extern_crate_name"].as_str().context("missing dependency alias")?;
            if dep != alias {
                ensure!(aliases.insert(dep, alias).is_none(), "duplicate dependency alias in {name}");
            }
        }
        let info = json!({"dependency_aliases":aliases,"package_id":unit["pkg_id"],"kind":unit["target"]["kind"],"source":unit["target"]["src_path"],"features":unit["features"],"profile":unit["profile"]});
        ensure!(expected.insert(name.clone(), info).is_none(), "duplicate target crate name {name}");
    }
    ensure!(expected.contains_key(&ident(app)), "application absent from Cargo units");
    Ok(expected)
}

pub(crate) fn validate_units<'a>(dir: &Path, names: impl IntoIterator<Item = &'a str>) -> Result<()> {
    let actual = records(dir)?;
    let names = names.into_iter().collect::<Vec<_>>();
    let required = names.iter().map(|name| PathBuf::from(format!("{name}.reach"))).collect::<BTreeSet<_>>();
    ensure!(
        required == actual,
        "missing or unexpected compiler units: {:?}",
        required.symmetric_difference(&actual).collect::<Vec<_>>()
    );
    for name in names {
        let file = streams::reader(&dir.join(format!("{name}.reach")))?;
        let header = file.lines().next().context("empty compiler trace")??;
        ensure!(header.starts_with(&format!("U\t{name}\t")), "wrong trace identity for {name}");
    }
    Ok(())
}

// A package ID cannot identify the bytes of a path dependency or a modified
// registry checkout. Bind the original source to each selected Cargo unit.
fn verify_source(unit: &Value, src: &Path) -> Result<()> {
    let file = Path::new(unit["source"].as_str().context("missing unit path")?);
    ensure!(file.parent() == Some(src), "source path differs from captured unit {}", src.display());
    ensure!(unit["original_sha256"] == crate::emit::hash(src)?, "source changed after capture {}", src.display());
    Ok(())
}

#[cfg(test)]
fn trace(repo: &Path, wrapper: &Path, dir: &Path, app: &str, flags: &[String]) -> Result<()> {
    trace_for(repo, wrapper, dir, app, flags, &[])
}

fn trace_for(repo: &Path, wrapper: &Path, dir: &Path, app: &str, flags: &[String], targets: &[String]) -> Result<()> {
    fs::create_dir_all(dir)?;
    let mut units = expected(repo, app, flags)?;
    let mut sources = BTreeMap::new();
    for (name, unit) in &mut units {
        let src = Path::new(unit["source"].as_str().context("missing unit path")?)
            .parent()
            .context("missing crate source")?
            .to_owned();
        unit["original_sha256"] = json!(crate::emit::hash(&src)?);
        sources.insert(name.clone(), src);
    }
    let mut watched = BTreeSet::new();
    for target in targets {
        let name = ident(target);
        ensure!(syn::parse_str::<syn::Ident>(&name).is_ok(), "invalid target {target}");
        ensure!(units.contains_key(&name), "no target unit {target}");
        ensure!(watched.insert(name.clone()), "duplicate target {target}");
        fs::write(dir.join(format!("{name}.index")), "")?;
        fs::write(dir.join(format!("{name}.watch")), "")?;
    }
    let mut cmd = Command::new("cargo");
    let epoch = manifest::configure(&mut cmd)?;
    cmd.current_dir(repo)
        .env("REACH_DIR", dir)
        .env("RUSTC_WRAPPER", wrapper)
        .env("CARGO_INCREMENTAL", "0")
        .args(["check", "--locked", "--quiet", "-j", "4", "--target", graph::TARGET, "-p", app, "--target-dir"])
        .arg(dir.join("build"))
        .arg("--message-format=json")
        .stdout(fs::File::create(dir.join("cargo.jsonl"))?)
        .args(flags);
    if !cmd.status()?.success() {
        for line in BufReader::new(fs::File::open(dir.join("cargo.jsonl"))?).lines() {
            let msg: Value = serde_json::from_str(&line?)?;
            if msg["message"]["level"] == "error" {
                bail!(
                    "application check failed: {}",
                    msg["message"]["rendered"].as_str().unwrap_or("compiler diagnostic unavailable")
                )
            }
        }
        bail!("application check failed, rejecting reduction")
    }
    validate_units(dir, units.keys().map(String::as_str))?;
    // Collect these before the recheck's disposable target directory is
    // released. Both comparison passes require identical unit manifests.
    let mut inputs = graph::reach(repo, &[app.to_owned()], flags)?.0;
    crate::script::import(&mut inputs, fs::File::open(dir.join("cargo.jsonl"))?)?;
    for (name, package) in &inputs {
        let evidence = crate::script::build_inputs(package)?;
        if !evidence.is_null() {
            let entry = units.get_mut(&ident(name)).with_context(|| format!("missing build unit {name}"))?;
            ensure!(entry["package_id"] == package.package_id, "mismatched build unit {name}");
            entry["build_inputs"] = evidence;
        }
    }
    drop(inputs);
    for (name, src) in &sources {
        verify_source(&units[name], src)?;
    }
    for name in watched {
        ensure!(dir.join(format!("{name}.obligations")).is_file(), "no expanded hook inventory for {name}");
    }
    crate::save_json(
        &dir.join("units.json"),
        &json!({"application":app,"flags":flags,"target":graph::TARGET,"source_date_epoch":epoch,"units":units}),
    )
}

fn removed(line: &str, cuts: &[Cut]) -> bool {
    let mut parts = line.split('\t');
    if !matches!(parts.next(), Some("D" | "R")) {
        return false;
    }
    let Some((path, at)) = parts.next().and_then(location) else { return false };
    let Some(owner) = parts.next() else { return false };
    cuts.iter().any(|c| c.path == Path::new(path) && c.range.contains(&at) && c.owners.iter().any(|n| n == owner))
}

// Compare ordered records within each unit. Only bodies in the exact source
// ranges excised by the pass can disappear. Never ignore an instance.
fn compare(before: &Path, after: &Path, cuts: &[Cut]) -> Result<Value> {
    manifest::require_equal(before, after)?;
    let files = records(before)?;
    ensure!(files == records(after)?, "target units changed");
    let ids = impl_ids::Renumber::new(before, after, cuts)?;
    let mut counts = [0usize; 3];
    let mut gone = 0;
    let mut dropped = 0;
    for name in &files {
        let watched = name.with_extension("watch");
        if before.join(&watched).exists() || after.join(&watched).exists() {
            let hooks = name.with_extension("obligations");
            ensure!(
                fs::read(before.join(&hooks))? == fs::read(after.join(&hooks))?,
                "expanded hooks or compile-time checks changed in {}",
                name.display()
            );
        }
        // A binary's trace alone can exceed 600 MiB.
        let old_root = before.join("build");
        let new_root = after.join("build");
        let mut moved_old = Vec::new();
        let mut moved_new = Vec::new();
        let mut next = ids.records(after, name, true, &mut moved_new)?;
        for line in ids.records(before, name, false, &mut moved_old)? {
            let line = line?;
            let line = line.as_str();
            if removed(line, cuts) {
                gone += 1;
                if line.starts_with("D\t") {
                    dropped += 1;
                }
                continue;
            }
            let actual = next.next().context("record missing in reduced build")??;
            let mapped = ids.translate(line);
            let line = mapped.as_deref().unwrap_or(line);
            ensure!(
                actual == line
                    || actual.replace(new_root.to_str().context("invalid build path")?, "$BUILD")
                        == line.replace(old_root.to_str().context("invalid build path")?, "$BUILD"),
                "different compiler record in {} near {} (expected) and {} (observed)",
                name.display(),
                line.chars().take(330).collect::<String>(),
                actual.chars().take(330).collect::<String>()
            );
            counts[match line.split('\t').next() {
                Some("U") => continue,
                Some("D") => 0,
                Some("R") => 1,
                Some("M") => 2,
                _ => bail!("malformed trace"),
            }] += 1;
        }
        ensure!(next.next().is_none(), "new compiler records in {}", name.display());
        drop(next);
        moved_old.sort_unstable();
        moved_new.sort_unstable();
        ensure!(moved_old == moved_new, "different renumbered instances in {}", name.display());
        counts[2] += moved_old.len();
    }
    let expected = cuts.iter().filter(|c| c.reason != markers::OMITTED).map(|c| c.owners.len()).sum::<usize>();
    ensure!(dropped == expected, "not all removed records were found");
    Ok(json!({"units":files.len(),"renumbered_bodies":ids.count(),"renumbered_targets":ids.target_count(),
            "retained_bodies":counts[0],"retained_references":counts[1],"mono_records":counts[2],"removed_records":gone}))
}

pub(crate) fn build_wrapper(dest: &Path) -> Result<()> {
    let out = Command::new("rustc").args(["--print", "sysroot"]).output()?;
    ensure!(out.status.success(), "missing Rust sysroot");
    let lib = Path::new(String::from_utf8(out.stdout)?.trim()).join("lib");
    let folder = tempfile::tempdir()?;
    let source = folder.path().join("reach.rs");
    fs::write(&source, crate::resolve::CAPTURE)?;
    fs::write(folder.path().join("widths.rs"), crate::resolve::WIDTHS)?;
    let status = Command::new("rustc")
        .env("RUSTC_BOOTSTRAP", "1")
        .args(["--edition", "2024"])
        .arg(source)
        .arg("-L")
        .arg(&lib)
        .arg("-C")
        .arg(format!("link-arg=-Wl,-rpath,{}", lib.display()))
        .arg("-o")
        .arg(dest)
        .status()?;
    ensure!(status.success(), "building compiler wrapper requires pinned rustc-dev");
    Ok(())
}

// In particular, removing a local function can make an unqualified
// reference in cfg(test) silently resolve to a different glob import.
// Compare typed MIR for every surviving body at the same source path.
fn check_removed_functions(before: &str, after: &str, cuts: &[Cut]) -> Result<()> {
    let mut expected = crate::projection::fingerprints(before)?;
    let current = crate::projection::fingerprints(after)?;
    let mut removed = BTreeSet::new();
    for cut in cuts {
        ensure!(cut.owners.len() == 1 || cut.reason == prefetch::REASON, "expected one free function");
        for (i, owner) in cut.owners.iter().enumerate() {
            let name = owner.splitn(3, ':').nth(2).context("missing local function name")?;
            let tag = if i == 0 { "function" } else { "anonymous constant" };
            let mut matches =
                expected.iter().filter_map(|(&(key, kind), &value)| (kind == tag && value == name).then_some(key));
            let key = matches.next().with_context(|| format!("missing {tag} {name}"))?;
            ensure!(
                matches.next().is_none() && removed.insert(key) && (i != 0 || expected.contains_key(&(key, "body"))),
                "ambiguous {tag} {name}"
            );
        }
    }
    expected.retain(|(key, _), _| !removed.contains(key));
    ensure!(expected == current, "removing an unused function changed retained typed MIR");
    Ok(())
}

fn apply_cuts(p: &graph::Package, copy: &Path, cuts: &[Cut]) -> Result<()> {
    let test = tempfile::tempdir()?;
    overlay(test.path(), cuts)?;
    for cut in cuts {
        let path = test.path().join("overlay").join(cut.path.canonicalize()?.strip_prefix("/")?);
        fs::copy(path, copy.join(cut.path.strip_prefix(&p.src)?))?;
    }
    Ok(())
}

fn local_check(
    graph: &Graph,
    resolver: &crate::resolve::Resolver<'_>,
    name: &str,
    cuts: &[Cut],
    dir: &Path,
) -> Result<(crate::graph::Package, Option<Value>)> {
    let p = &graph[name];
    let projected = crate::resources::snapshot(p, &dir.join(ident(name)))?;
    let copy = &projected.src;
    let id = ident(name);
    let mut bodies = Vec::new();
    if cuts.iter().any(|c| matches!(c.reason, MUTATE_ENV | prefetch::REASON)) {
        ensure!(cuts.iter().all(|c| c.reason == cuts[0].reason), "mixed function projection");
        bodies.push((false, resolver.function_fingerprints(&id, p, copy, false)?));
        // The application graph need not include a workspace crate's
        // dev dependencies. Resolve them from the locked test graph
        // before comparing both sides, or refuse the removal.
        let (tests, _) = crate::test_scope::TestScope::inspect(&id, p, resolver, || {
            resolver.function_fingerprints(&id, p, copy, true)
        })?;
        bodies.push((true, tests.context("missing test inputs for checking unused functions")?));
    }
    apply_cuts(p, copy, cuts)?;
    // A candidate also has to preserve the input crate's lint contract.
    // In particular, a Debug impl can be required without a call to fmt.
    let adapted = match resolver.check_lints(&id, p, copy, false) {
        Ok(()) => None,
        Err(primary) if p.registry_dependency() => match lint::same_borrows(resolver, &id, p, &projected) {
            Ok(proof) => Some(proof),
            Err(reason) => bail!("{primary}\nRaw slice check: {reason:#}"),
        },
        Err(err) => return Err(err),
    };
    for (test, before) in bodies {
        if test {
            resolver.check_lints(&id, p, copy, true)?;
        }
        let after = resolver.function_fingerprints(&id, p, copy, test)?;
        check_removed_functions(&before, &after, cuts)
            .with_context(|| format!("checking {} removal (test={test})", cuts[0].reason))?;
    }
    if adapted.is_none() && cuts.iter().any(|c| matches!(c.reason, DEBUG | markers::views::IMPL)) {
        // unwrap() in a test, for example, can require Debug without
        // instantiating fmt in the selected application. Keep the derive
        // if we cannot check the projected tests, including dev inputs.
        let (checked, _) = crate::test_scope::TestScope::inspect(&id, p, resolver, || {
            resolver.check_lints(&id, p, copy, true).map(|()| String::new())
        })?;
        ensure!(checked.is_some(), "missing test inputs for checking the projected library");
    }
    if cuts.iter().any(|c| c.reason == markers::storage::STORAGE) {
        ensure!(cuts.iter().all(|c| c.reason == markers::storage::STORAGE), "mixed owner projections");
        lint::owner_snapshot(resolver, &id, p, &projected, cuts)?;
    }
    crate::resources::verify(&projected)?;
    Ok((projected, adapted))
}

fn concrete_inventory(items: &BTreeSet<String>) -> Value {
    use sha2::{Digest, Sha256};
    let mut hash = Sha256::new();
    for value in items {
        hash.update((value.len() as u64).to_le_bytes());
        hash.update(value.as_bytes());
    }
    let digest = hash.finalize().iter().map(|b| format!("{b:02x}")).collect::<String>();
    json!({"distinct":items.len(),"ordered_length_prefixed_sha256":digest})
}

/// Survey even a dependency whose closure the translator cannot generate.
/// No reachability-based edits, reduction or compilation claims here.
pub fn inventory(app: &str, targets: &[String], flags: &[String], output: &Path) -> Result<()> {
    let repo = Path::new(env!("CARGO_MANIFEST_DIR")).ancestors().nth(3).unwrap();
    let scratch = tempfile::Builder::new().prefix("bald-inventory-").tempdir()?;
    let wrapper = scratch.path().join("compiler");
    build_wrapper(&wrapper)?;
    let original = scratch.path().join("original");
    let flags = [flags, &["--bin".to_string(), app.into()]].concat();
    fs::create_dir(&original)?;
    fs::write(original.join("inventory"), "")?;
    trace_for(repo, &wrapper, &original, app, &flags, targets)?;
    let data = read(&original, targets)?;
    let mut report: Value = serde_json::from_slice(&fs::read(original.join("units.json"))?)?;
    report["scope"] = json!("compiler selection for one Cargo check, including uncalled bodies and library exports");
    report["platform"] = platform::read(&original)?;
    for (name, ev) in data {
        println!("{name}: {} consumer units, {} concrete records", ev.consumers.len(), ev.mono_records);
        report["libraries"][&name] = json!({
            "consumer_references":ev.consumers, "emitted_by_unit":ev.emitted, "mono_records":ev.mono_records
        });
    }
    crate::save_json(&output.join("report.json"), &report)
}

struct Selection {
    roots: Vec<String>,
    selected: BTreeSet<String>,
    watch: Vec<String>,
    downstream: bool,
}

// An application or workspace-library request keeps all of its callers.
// Only external dependencies participate in general API reduction. The
// two workspace rules have narrower, independent eligibility checks.
fn selection(graph: &Graph, app: &str, request: &[String]) -> Result<Selection> {
    ensure!(request.iter().collect::<BTreeSet<_>>().len() == request.len(), "duplicate dependency");
    let roots = if request.is_empty() { vec![app.to_owned()] } else { request.to_vec() };
    let selected = graph::closure(graph, &roots)?;
    let downstream = roots.iter().any(|name| !graph[name].external);
    let watch =
        if downstream { selected.iter().filter(|n| graph[*n].external).cloned().collect() } else { roots.clone() };
    Ok(Selection { roots, selected, watch, downstream })
}

// The first capture stays live for its build scripts and host macros.
// Its completed Cargo check will never run again. The observer and the
// comparison read the separate .reach traces, not Cargo's target rmeta.
// Only touch explicit target library artifacts in our private scratch.
fn release_check_metadata(original: &Path) -> Result<()> {
    let target = original.join("build").join(graph::TARGET).canonicalize()?;
    ensure!(target.starts_with(original.canonicalize()?), "build target outside the application scratch");
    let mut files = BTreeSet::new();
    for line in BufReader::new(fs::File::open(original.join("cargo.jsonl"))?).lines() {
        let row: Value = serde_json::from_str(&line?)?;
        if row["reason"] != "compiler-artifact" || row["target"]["kind"] != json!(["lib"]) {
            continue;
        }
        for path in serde_json::from_value::<Vec<PathBuf>>(row["filenames"].clone())? {
            if path.extension().is_some_and(|ext| ext == "rmeta") && path.starts_with(&target) {
                ensure!(
                    path.is_file() && !path.is_symlink() && path.canonicalize()? == path,
                    "unexpected target metadata path"
                );
                files.insert(path);
            }
        }
    }
    for file in files {
        fs::remove_file(file)?;
    }
    Ok(())
}

pub fn run(app: &str, targets: &[String], flags: &[String], output: &Path) -> Result<()> {
    let base = Path::new(env!("CARGO_MANIFEST_DIR"));
    let repo = base.ancestors().nth(3).unwrap();
    // Keep several GiB of throwaway traces off the report volume when
    // the caller selects a separate TMPDIR, like the other compiler passes.
    let scratch = tempfile::Builder::new().prefix("bald-reach-").tempdir()?;
    let flags = [flags, &["--bin".to_string(), app.into()]].concat();
    check_target(repo, scratch.path(), app, targets, &flags, output)
}

// The CLI always selects its named binary. Integration tests can also
// run the same capture and validation on a locked library dependency
// graph while keeping its OUT_DIR inputs alive for a native Rust client.
fn check_target(
    repo: &Path,
    scratch: &Path,
    app: &str,
    targets: &[String],
    flags: &[String],
    output: &Path,
) -> Result<()> {
    let wrapper = scratch.join("compiler");
    build_wrapper(&wrapper)?;
    let original = scratch.join("original");
    let reduced = scratch.join("reduced");
    let graph = graph::reach(repo, &[app.to_owned()], flags)?.0;
    let Selection { watch: watched, downstream, selected, .. } = selection(&graph, app, targets)?;
    let hints = if downstream { prefetch::watch(&graph, &selected)? } else { vec![] };
    if downstream {
        fs::create_dir_all(&original)?;
        fs::write(original.join("observe-widths"), "")?;
    }
    drop(graph);
    let capture = |dir: &Path| {
        if downstream && !dir.join("bindings-only").exists() {
            fs::create_dir_all(dir)?;
            fs::write(dir.join("observe-cells"), "")?;
            for n in &hints {
                fs::write(dir.join(format!("{}.watch", ident(n))), "")?;
            }
        }
        trace_for(repo, &wrapper, dir, app, flags, &watched)
    };
    eprintln!("Capturing the original Rust build for {app}");
    capture(&original)?;
    release_check_metadata(&original)?;
    let compact = |dir: &Path| -> Result<()> {
        let (from, to) = streams::compact(dir)?;
        if from != 0 {
            eprintln!("Verified private trace compression from {from} to {to} bytes");
        }
        Ok(())
    };
    compact(&original)?;
    evaluate(repo, app, targets, flags, (&original, &reduced), output, |dir| {
        if dir == reduced {
            eprintln!("Checking the reduced Rust build for {app}");
        } else {
            eprintln!("Checking the combined layout edits for {app}");
        }
        capture(dir)?;
        // Rechecks consume the trace and manifests only. Keep the original
        // build for OUT_DIR imports, but release the private target directory
        // of each recheck before the next application build.
        fs::remove_dir_all(dir.join("build"))?;
        if dir == reduced {
            compact(dir)?;
        }
        Ok(())
    })
}

enum Layout {
    Dispatch(layout::Dispatch),
    Trait(anchors::Change),
    Display(Box<markers::dyn_format::Projection>),
    Volatile(anchors::Change),
    Width(Box<widths::Applied>),
    Owned(Box<owned::Change>),
}
impl Layout {
    fn report(&self) -> &Value {
        match self {
            Self::Dispatch(v) => &v.patch.report,
            Self::Trait(c) | Self::Volatile(c) => &c.report,
            Self::Display(c) => &c.patch.report,
            Self::Width(c) => &c.patch.report,
            Self::Owned(c) => &c.report,
        }
    }
}
fn evaluate(
    repo: &Path,
    app: &str,
    targets: &[String],
    flags: &[String],
    (original, reduced): (&Path, &Path),
    output: &Path,
    recheck: impl Fn(&Path) -> Result<()>,
) -> Result<()> {
    let (mut graph, inventory) = graph::reach(repo, &[app.to_owned()], flags)?;
    let Selection { roots, selected, watch, downstream } = selection(&graph, app, targets)?;
    let units: Value = serde_json::from_slice(&fs::read(original.join("units.json"))?)?;
    ensure!(units["application"] == app && units["flags"] == json!(flags), "trace configuration differs from request");
    for target in &selected {
        verify_source(&units["units"][ident(target)], &graph[target].src)?;
        ensure!(
            graph[target].aliases_match(&units["units"][ident(target)]),
            "Cargo dependency aliases changed for {target}"
        );
        ensure!(original.join(format!("{}.reach", ident(target))).exists(), "missing compiler unit {target}");
    }
    let build = crate::script::import(&mut graph, fs::File::open(original.join("cargo.jsonl"))?)?;
    for name in &selected {
        ensure!(
            crate::script::build_inputs(&graph[name])? == units["units"][ident(name)]["build_inputs"],
            "Cargo inputs changed before translation of {name}"
        );
    }
    if downstream {
        fs::create_dir_all(output)?;
        crate::save_json(&output.join("cargo-units.json"), &inventory)?;
        crate::save_json(&output.join("cargo-build.json"), &build)?;
    }
    drop(inventory);
    let order: Vec<_> = graph::order(&graph).into_iter().filter(|n| selected.contains(n)).collect();
    ensure!(downstream || order.len() == selected.len(), "unsupported dependencies in requested subset");
    let mut available = watch.iter().filter(|n| order.contains(n)).cloned().collect::<Vec<_>>();
    // A workspace crate can have an unused, platform-specific process
    // mutation wrapper too. Only the std operation identified by rustc
    // nominates it. Keep all other workspace API and layout rules as-is.
    let mut environment = BTreeSet::new();
    if downstream {
        for n in &order {
            if !graph[n].external && original.join(format!("{}.environment", ident(n))).try_exists()? {
                available.push(n.clone());
                environment.insert(n.clone());
            }
        }
    }
    let watched = order
        .iter()
        .filter(|n| {
            !graph[*n].external && !environment.contains(*n) && original.join(format!("{}.watch", ident(n))).is_file()
        })
        .cloned()
        .collect::<Vec<_>>();
    let mut inspect = available.clone();
    inspect.extend_from_slice(&watched);
    let mut unwind = unwind::Uses::default();
    let mut data = read_observed(original, &inspect, records(original)?, &mut unwind)?;
    let hints = prefetch::plan(&graph, &watched, &data)?;
    available.extend(hints.keys().cloned());
    let targets = available.as_slice();
    // Per-unit emission is only needed by the separate inventory command.
    // Whole-program equality is checked on the original trace files below.
    for ev in data.values_mut() {
        ev.emitted.clear();
    }
    let mut accepted = vec![];
    let mut results = BTreeMap::new();
    let copies = tempfile::tempdir()?;
    let mut replacements = BTreeMap::new();
    let local = crate::resolve::Resolver::new(&graph)?;
    for target in targets {
        let ev = data.get_mut(&ident(target)).context("missing compiler evidence")?;
        let src = &graph[target].src;
        let mut view_refusal = None;
        let mut cuts = if let Some(family) = hints.get(target) {
            family.clone()
        } else {
            plan(src, ev).with_context(|| format!("checking removable items in {target}"))?
        };
        if environment.contains(target) {
            cuts.retain(|cut| cut.reason == MUTATE_ENV);
        } else if !hints.contains_key(target) {
            cuts.extend(
                markers::plan(original, &ident(target), src)
                    .with_context(|| format!("checking marker impls in {target}"))?,
            );
            cuts.extend(
                markers::ownership(original, &ident(target), src, ev)
                    .with_context(|| format!("checking ownership transfers in {target}"))?,
            );
            match markers::views::plan(original, &ident(target), &graph[target], ev, &local, &cuts) {
                Ok(proposals) => cuts.extend(proposals),
                Err(error) => view_refusal = Some(format!("{error:#}")),
            }
            // A collection can contain candidates already found above. Use a
            // single whole-owner proposal so a range is never erased twice.
            let storage = markers::storage::plan(original, &ident(target), src, ev)
                .with_context(|| format!("checking storage APIs in {target}"))?;
            if !storage.is_empty() {
                cuts = storage;
            }
        }
        let proposals = cuts
            .iter()
            .map(|c| {
                json!({
                    "source":c.path.strip_prefix(src).unwrap(),
                    "start":c.range.start,"end":c.range.end,"owners":c.owners,"reason":c.reason
                })
            })
            .collect::<Vec<_>>();
        let bodies = ev.defs.values().map(Vec::len).sum::<usize>();
        let emitted = ev
            .defs
            .iter()
            .map(|(path, defs)| defs.iter().filter(|(byte, _)| ev.used.contains(&format!("{path}:{byte}"))).count())
            .sum::<usize>();
        let mut result = json!({
            "package_id":graph[target].package_id, "features":graph[target].features,
            "original_sha256":units["units"][ident(target)]["original_sha256"],
            "bodies":bodies,
            "bodies_at_instantiated_locations":emitted,
            "consumer_references":ev.consumers,
            "referenced_names":ev.references.len(),
            "instantiated_names":ev.instances.len(), "mono_records":ev.mono_records,
            "candidates":proposals,
            "decision":"unchanged"
        });
        if downstream {
            result["concrete_inventory"] = concrete_inventory(&ev.concrete);
        } else {
            result["concrete_items"] = json!(ev.concrete);
        }
        if let Some(message) = view_refusal {
            result["retained_views"] = json!(message);
        }
        ev.concrete.clear();
        if !cuts.is_empty() {
            let mut checked = local_check(&graph, &local, target, &cuts, copies.path());
            // Keep derives required by a public API while independently
            // testing the other proposed removals. Never suppress the lint.
            if let Err(ref error) = checked
                && cuts.iter().any(|c| c.reason == DEBUG)
                && cuts.iter().any(|c| c.reason != DEBUG)
            {
                let diagnostic = error.to_string().lines().take(6).map(String::from).collect::<Vec<_>>();
                let retry = copies.path().join("with-derives");
                fs::create_dir_all(&retry)?;
                cuts.retain(|c| c.reason != DEBUG);
                result["retained_derives"] = json!({"diagnostic":diagnostic,
                    "candidates":result["candidates"].as_array().unwrap().iter().filter(|c|c["reason"]==DEBUG).collect::<Vec<_>>()});
                result["candidates"].as_array_mut().unwrap().retain(|c| c["reason"] != DEBUG);
                checked = local_check(&graph, &local, target, &cuts, &retry);
            }
            match checked {
                Ok((projected, adapted)) => {
                    if let Some(evidence) = adapted {
                        result["projection_lint_check"] = evidence;
                    }
                    accepted.extend(cuts);
                    replacements.insert(target.clone(), projected);
                    result["decision"] = json!("pending");
                }
                Err(e) => {
                    result["decision"] = json!("rejected");
                    result["diagnostic"] = json!(e.to_string().lines().take(6).collect::<Vec<_>>());
                }
            }
        }
        results.insert(target, result);
    }
    // These workspace units participate only in the prefetch check.
    // One failed local check keeps the family intact in every unit.
    for n in &watched {
        data.remove(&ident(n));
    }
    let failed = hints.keys().filter(|n| results[*n]["decision"] == "rejected").cloned().collect::<Vec<_>>();
    let joint = if failed.is_empty() {
        let edits = hints.keys().map(|n| (n.clone(), replacements[n].clone())).collect();
        prefetch::check_together(&graph, &local, &edits)
    } else {
        Err(anyhow::anyhow!("retained with prefetch family in {}", failed.join(", ")))
    };
    if let Err(error) = joint {
        let diagnostic = format!("{error:#}").lines().take(6).map(str::to_owned).collect::<Vec<_>>();
        accepted.retain(|c| c.reason != prefetch::REASON);
        for n in hints.keys() {
            replacements.remove(n);
            let result = results.get_mut(n).unwrap();
            if result["decision"] != "rejected" {
                result["decision"] = json!("rejected");
                result["diagnostic"] = json!(diagnostic);
            }
        }
    }
    drop(local);
    fs::create_dir_all(output)?;
    let path = output.join("report.json");
    let mut report = json!({"expected_units":units["units"],"application":app,"flags":flags,"target":graph::TARGET,
        "source_date_epoch":units["source_date_epoch"],"libraries":results,"validated":false,"scope":"selected application only"});
    crate::save_json(&path, &report)?;
    let sources: BTreeMap<_, _> = graph.iter().map(|(n, p)| (n.clone(), p.src.clone())).collect();
    if !accepted.is_empty() {
        overlay(reduced, &accepted)?;
        for n in &environment {
            // The call itself may now be gone. Still capture and compare
            // expanded hooks, asm and anonymous compile-time checks.
            fs::write(reduced.join(format!("{}.watch", ident(n))), "")?;
        }
        markers::storage::request(original, reduced, &accepted)?;
        recheck(reduced)?;
        report["comparison"] = compare(original, reduced, &accepted)?;
        for (target, projected) in replacements {
            report["libraries"][&target]["decision"] = json!("application subset");
            crate::resources::verify(&projected)?;
            graph.insert(target, projected);
        }
    }
    crate::save_json(&path, &report)?;
    println!("Application reachability report: {}", path.display());
    // Trial all changes together, exactly as they will be emitted. Each
    // edited unit has its own checks. All other units must match verbatim.
    let mut changes = BTreeMap::new();
    for n in &order {
        if environment.contains(n) {
            continue;
        }
        let unit = ident(n);
        let Some(ev) = data.get(&unit) else { continue };
        let dir = copies.path().join(format!("layout-{unit}"));
        let projected = match crate::resources::snapshot(&graph[n], &dir) {
            Ok(projected) => projected,
            Err(e) => {
                report["libraries"][n]["layout_refusal"] = json!(format!("projection input: {e:#}"));
                continue;
            }
        };
        let previous = graph.insert(n.clone(), projected).unwrap();
        let resolver = crate::resolve::Resolver::new(&graph)?;
        let proposal = if !ev.volatile.is_empty() {
            layout::apply(ev, &sources[n], &unit, &graph[n], &resolver).map(|v| Some(Layout::Dispatch(v)))
        } else {
            let before = if accepted.is_empty() { original } else { reduced };
            markers::dyn_format::apply(before, &sources[n], &unit, &graph[n], &resolver).and_then(|v| match v {
                Some(v) => Ok(Some(Layout::Display(Box::new(v)))),
                None => trait_layout::apply(ev, &sources[n], &unit, &graph[n], &resolver).map(|v| v.map(Layout::Trait)),
            })
        };
        drop(resolver);
        match proposal {
            Ok(Some(change)) => {
                report["libraries"][n]["layout"] = change.report().clone();
                report["libraries"][n]["layout_validated"] = json!(false);
                changes.insert(unit, (n, change));
            }
            otherwise => {
                graph.insert(n.clone(), previous);
                if let Err(e) = otherwise {
                    report["libraries"][n]["layout_refusal"] = json!(format!("{e:#}"));
                }
            }
        }
    }
    crate::save_json(&path, &report)?;
    if downstream && original.join("observe-widths").is_file() {
        let mut edits = widths::prepare(original, &mut graph, &order, copies.path(), &mut report)?;
        for n in &order {
            if let Some(edit) = edits.remove(n) {
                report["widths"][n] = edit.patch.report.clone();
                report["widths"][n]["validated"] = json!(false);
                ensure!(
                    changes.insert(ident(n), (n, Layout::Width(Box::new(edit)))).is_none(),
                    "overlapping layout changes"
                );
            }
        }
        ensure!(edits.is_empty(), "width edits outside the selected libraries");
        crate::save_json(&path, &report)?;
    }
    if downstream {
        let mut edits = volatile::prepare(&mut graph, &order, &data, copies.path(), &mut report)?;
        for n in &order {
            if let Some(edit) = edits.remove(n) {
                let library = &mut report["libraries"][n];
                if library.is_null() {
                    // Direct consumers in the workspace have no API-removal
                    // inventory, but still need an auditable layout record.
                    *library = json!({"decision":"unchanged","package_id":graph[n].package_id,
                        "features":graph[n].features,"original_sha256":units["units"][ident(n)]["original_sha256"]});
                }
                library.as_object_mut().context("missing volatile library")?.remove("layout_refusal");
                library["layout"] = edit.report.clone();
                library["layout_validated"] = json!(false);
                ensure!(
                    changes.insert(ident(n), (n, Layout::Volatile(edit))).is_none(),
                    "overlapping volatile projection"
                );
            }
        }
        ensure!(edits.is_empty(), "volatile edits outside application");
        crate::save_json(&path, &report)?;
    }
    if reduced.join("storage-ids").is_file() {
        let mut owners = owned::prepare(reduced, &mut graph, copies.path(), &mut report)?;
        for n in sources.keys() {
            if let Some(edit) = owners.remove(n) {
                let library = &mut report["libraries"][n];
                if library.is_null() {
                    *library = json!({"decision":"unchanged","package_id":graph[n].package_id,
                       "features":graph[n].features,"original_sha256":units["units"][ident(n)]["original_sha256"]});
                }
                library["layout"] = edit.report.clone();
                library["layout_validated"] = json!(false);
                ensure!(
                    changes.insert(ident(n), (n, Layout::Owned(Box::new(edit)))).is_none(),
                    "overlapping owner edits for {n}"
                );
            }
        }
        ensure!(owners.is_empty(), "owning pointer change outside application");
        crate::save_json(&path, &report)?;
    }
    if !changes.is_empty() {
        let trial = tempfile::tempdir_in(original.parent().unwrap())?;
        overlay(trial.path(), &accepted)?;
        for &(n, ref change) in changes.values() {
            if let Layout::Owned(owner) = change {
                owner.stage(trial.path(), &sources[n])?;
                continue;
            }
            let primary = change.report()["source"].as_str().context("missing layout source")?;
            for path in std::iter::once(primary).chain(change.report()["additional_source"].as_str()) {
                let relative = Path::new(path);
                let input = sources[n].join(relative).canonicalize()?;
                ensure!(input.starts_with(sources[n].canonicalize()?), "layout outside crate");
                let file = trial.path().join("overlay").join(input.strip_prefix("/")?);
                fs::create_dir_all(file.parent().unwrap())?;
                fs::copy(graph[n].src.join(relative), file)?;
            }
        }
        fs::write(trial.path().join("bindings-only"), "")?;
        recheck(trial.path())?;
        let before = if accepted.is_empty() { original } else { reduced };
        layout::validate(before, trial.path(), &data, &changes)?;
        for &(n, ref change) in changes.values() {
            if matches!(change, Layout::Width(_)) {
                report["widths"][n]["validated"] = json!(true);
            } else {
                report["libraries"][n]["layout_validated"] = json!(true);
            }
        }
        crate::save_json(&path, &report)?;
    }
    let panic = unwind.report(&units["units"], &selected.iter().map(|s| ident(s)).collect(), &accepted)?;
    if panic["unwinding_references"] != 0 {
        eprintln!(
            "Rattle aborts on panic. The application retains {} references to panic handling in Rust units built with unwinding. See panic_handling in report.json.",
            panic["unwinding_references"]
        );
    }
    if downstream {
        let layouts = crate::cell_union::observations(original)?;
        if !accepted.is_empty() {
            ensure!(layouts == crate::cell_union::observations(reduced)?, "union layouts changed after reduction");
        }
        for n in &selected {
            if let Some(rows) = layouts.get(&ident(n)) {
                graph.get_mut(n).unwrap().cell_layouts.clone_from(rows);
                report["cell_layouts"][n] = json!(rows);
            }
        }
    }
    report["panic_handling"] = panic;
    report["validated"] = json!(true);
    crate::save_json(&path, &report)?;
    eprintln!("Rust validation passed for {app}. Starting translation of the selected packages.");
    drop(changes);
    drop(data);
    if downstream {
        release_records(original, &units["units"])?;
        if !accepted.is_empty() {
            release_records(reduced, &units["units"])?;
        }
        // The same generators, checks and blocked-dependency accounting as
        // an ordinary probe. Do not expose these packages to library builds.
        let sources =
            selected.iter().map(|n| (n, sources.get(n).unwrap_or(&graph[n].src).clone())).collect::<BTreeMap<_, _>>();
        let outcome = crate::translate(
            graph,
            selected.clone(),
            output,
            crate::Translation {
                action: "reach".into(),
                roots,
                flags: flags.to_vec(),
                manual: Default::default(),
                driver: None,
                comparison: Default::default(),
                registry_test: false,
                application: Some(&report),
                exports: None,
            },
        );
        for (name, src) in sources {
            verify_source(&units["units"][ident(name)], &src)?;
        }
        if output.join("plan.json").exists() {
            let plan: Value = serde_json::from_slice(&fs::read(output.join("plan.json"))?)?;
            let mut labels = BTreeMap::new();
            for name in &selected {
                if let Some(label) = plan["packages"][name]["label"].as_str() {
                    labels.insert(name, label);
                }
            }
            report["labels"] = json!(labels);
            crate::save_json(&path, &report)?;
        }
        return outcome;
    }
    let (root, tools) = crate::staging::workspace()?;
    // Keep a generation refusal local to its dependent closure. The
    // application validation above is independent of Rattle acceptance.
    let mut labels = BTreeMap::new();
    let mut failures = BTreeMap::new();
    {
        let resolver = crate::resolve::Resolver::new(&graph)?;
        for n in &order {
            if graph[n].deps.iter().any(|dep| !labels.contains_key(dep)) {
                continue;
            }
            match crate::emit::generate(&root, n, &graph[n], &labels, &resolver) {
                Ok((label, changes)) => {
                    report["libraries"][n]["transformations"] = json!(changes);
                    labels.insert(n.clone(), label);
                }
                Err(error) => {
                    failures.insert(n.clone(), format!("{error:#}"));
                }
            }
        }
    }
    for (n, reason) in failures {
        eprintln!("{n} generation: {reason}");
        graph.get_mut(&n).unwrap().blockers.insert(reason);
    }
    for target in targets {
        verify_source(&units["units"][ident(target)], &sources[target])?;
    }
    report["labels"] = json!(labels);
    crate::save_json(&path, &report)?;
    crate::probe::run(&root, &tools, &graph, &order, &labels, output)
}

#[cfg(test)]
mod crossbeam_tests;

#[cfg(test)]
mod tests {
    use super::*;
    use crate::graph::Package;

    #[test]
    fn release_only_validated_trace_streams() -> Result<()> {
        let tmp = tempfile::tempdir()?;
        let dir = tmp.path();
        let unit = dir.join("lib.reach");
        let script = dir.join("lib.json");
        fs::write(&unit, "U")?;
        fs::write(&script, "{}")?;
        assert!(release_records(dir, &json!({"app":{}})).is_err());
        assert!(unit.exists());
        release_records(dir, &json!({"lib":{}}))?;
        assert!(!unit.exists() && script.is_file());
        #[cfg(unix)]
        {
            std::os::unix::fs::symlink(&script, &unit)?;
            assert!(release_records(dir, &json!({"lib":{}})).is_err());
            assert!(script.is_file() && unit.is_symlink());
        }
        Ok(())
    }

    #[test]
    fn retain_script_and_host_inputs_during_rechecks() -> Result<()> {
        let scratch = tempfile::tempdir()?;
        let original = scratch.path();
        let target = original.join("build").join(graph::TARGET);
        fs::create_dir_all(&target)?;
        let private = target.join("libabc.rmeta");
        let host = original.join("build/procedure.so");
        let other = original.join("libabc.rmeta");
        let script = target.join("generated.rmeta");
        for file in [&private, &host, &other, &script] {
            fs::write(file, b"bytes")?;
        }
        let log = original.join("cargo.jsonl");
        let row = |path: &Path| {
            json!({"reason":"compiler-artifact","target":{"kind":["lib"]},"filenames":[path]}).to_string()
        };
        let link = target.join("linked.rmeta");
        std::os::unix::fs::symlink(&other, &link)?;
        fs::write(&log, [row(&private), row(&link)].join("\n"))?;
        assert!(release_check_metadata(original).is_err() && private.exists() && other.exists());
        fs::write(log, [row(&private), row(&private), row(&other), row(&host)].join("\n"))?;
        release_check_metadata(original)?;
        assert!(!private.exists() && host.exists() && other.exists() && script.exists());
        Ok(())
    }

    #[test]
    fn public_derives_can_be_required_without_a_call() -> Result<()> {
        let temp = tempfile::tempdir()?;
        let src = temp.path().join("src");
        fs::create_dir(&src)?;
        let file = src.join("lib.rs");
        let header = "#![deny(missing_debug_implementations)]\n";
        let derive = "#[derive(Debug)]";
        fs::write(&file, format!("{header}{derive}\npub struct Example;\n"))?;
        let graph = Graph::from([(
            "example".into(),
            Package { src: src.clone(), edition: "2024".into(), ..Default::default() },
        )]);
        let r = crate::resolve::Resolver::new(&graph)?;
        r.check_lints("example", &graph["example"], &src, false)?;
        let cut = Cut { path: file, range: header.len()..header.len() + derive.len(), owners: vec![], reason: DEBUG };
        let error = local_check(&graph, &r, "example", &[cut], temp.path()).unwrap_err();
        ensure!(error.to_string().contains("missing_debug_implementations"), "wrong diagnostic: {error}");
        Ok(())
    }

    #[test]
    fn tests_can_require_debug_without_an_application_call() -> Result<()> {
        let temp = tempfile::tempdir()?;
        let src = temp.path().join("src");
        fs::create_dir(&src)?;
        let file = src.join("lib.rs");
        let derive = "#[derive(Debug)]";
        let input = format!("{derive}\npub struct Fault;\n#[test] fn reads() {{ Ok::<_, Fault>(1u8).unwrap(); }}\n");
        fs::write(&file, &input)?;
        let graph = Graph::from([(
            "example".to_owned(),
            Package { src: src.clone(), edition: "2024".into(), ..Default::default() },
        )]);
        let r = crate::resolve::Resolver::new(&graph)?;
        r.check_lints("example", &graph["example"], &src, true)?;
        let cut = Cut { path: file.clone(), range: 0..derive.len(), owners: vec![], reason: DEBUG };
        let error = local_check(&graph, &r, "example", std::slice::from_ref(&cut), temp.path()).unwrap_err();
        ensure!(
            error.to_string().contains("Debug") && error.to_string().contains("E0277"),
            "unexpected failure: {error:#}"
        );
        assert_eq!(fs::read_to_string(&file)?, input);
        fs::write(&file, input.replace(".unwrap()", ".ok()"))?;
        let control = temp.path().join("independent");
        fs::create_dir(&control)?;
        let (edited, _) = local_check(&graph, &r, "example", &[cut], &control)?;
        assert!(!fs::read_to_string(edited.src.join("lib.rs"))?.contains(derive));
        Ok(())
    }

    #[test]
    fn compact_inventory_preserves_string_boundaries() {
        let fingerprint = |a: &str, b: &str| concrete_inventory(&BTreeSet::from([a.into(), b.into()]));
        assert_eq!(fingerprint("a", "bc"), fingerprint("bc", "a"));
        assert_ne!(fingerprint("a", "bc"), fingerprint("ab", "c"));
        assert_eq!(fingerprint("a", "a")["distinct"], 1);
    }

    #[test]
    fn bind_capture_to_sources() -> Result<()> {
        let root = tempfile::tempdir()?;
        let file = root.path().join("lib.rs");
        fs::write(&file, "pub fn checksum() -> u32 { 1 }")?;
        let unit = json!({"source":file,"original_sha256":crate::emit::hash(root.path())?});
        verify_source(&unit, root.path())?;
        fs::write(&file, "pub fn checksum() -> u32 { 2 }")?;
        assert!(verify_source(&unit, root.path()).unwrap_err().to_string().contains("source changed"));
        assert!(verify_source(&json!({"source":file}), root.path()).is_err());
        Ok(())
    }

    #[test]
    fn only_isolated_platform_impls_are_candidates() -> Result<()> {
        let code = r#"
/// An extension with no regular items.
#[cfg(unix)]
mod bindings {
    use super::Resource;
    use std::os::unix::io::{AsRawFd, RawFd};
    impl<T> AsRawFd for Resource<T> {
        fn as_raw_fd(&self) -> RawFd { self.fd }
    }
}
"#;
        let qualifies = |src: &str| -> Result<bool> {
            let mut candidates = Candidates::default();
            candidates.visit_file(&syn::parse_file(src)?);
            Ok(candidates.0.len() == 1 && src[candidates.0[0].0.clone()].trim() == src.trim())
        };
        assert!(qualifies(code)?);
        for (from, to) in [
            ("#[cfg(unix)]", ""),
            ("cfg(unix)", "cfg(windows)"),
            ("mod bindings", "pub mod bindings"),
            ("use super", "pub use super"),
            ("std::os::unix", "other::os::unix"),
            ("AsRawFd, RawFd", "*"),
            ("impl<T>", "const CHECK: () = (); impl<T>"),
            ("impl<T>", "extra!(); impl<T>"),
            ("impl<T>", "#[cfg(test)] impl<T>"),
            ("impl<T>", "unsafe impl<T>"),
            ("impl<T>", "impl"),
            ("AsRawFd for", "AnotherTrait for"),
            ("fn as_raw_fd", "type Item = T; fn as_raw_fd"),
            ("fn as_raw_fd", "#[inline] fn as_raw_fd"),
        ] {
            let src = code.replace(from, to);
            assert!(!qualifies(&src)?, "{src}");
        }
        Ok(())
    }

    #[test]
    fn compare_rejects_changed_resolution_and_mono() -> Result<()> {
        let a = tempfile::tempdir()?;
        let b = tempfile::tempdir()?;
        for dir in [&a, &b] {
            fs::write(dir.path().join("units.json"), "{}")?;
        }
        for dir in [&a, &b] {
            fs::write(dir.path().join("unit.reach"), "U\tunit\t01\n")?;
            assert!(validate_units(dir.path(), ["unit", "missing"]).is_err());
            validate_units(dir.path(), ["unit"])?;
        }
        let name = "unit.reach";
        let cut = Cut { path: "file".into(), range: 0..5, owners: vec!["f".into()], reason: "test" };
        let cuts = [cut];
        let keep = "D\tfile:6\tg\nR\tfile:6\tg\tfile:8\tlib:method\tu8\nM\tlib:method\tfile:11\tfn method::<u8>\n";
        fs::write(a.path().join(name), format!("D\tfile:2\tf\n{keep}"))?;
        fs::write(b.path().join(name), keep)?;
        compare(a.path(), b.path(), &cuts)?;
        fs::write(b.path().join("units.json"), r#"{"flags":["--release"]}"#)?;
        assert!(compare(a.path(), b.path(), &cuts).unwrap_err().to_string().contains("configuration"));
        fs::write(b.path().join("units.json"), "{}")?;
        let same =
            "D\tfile:6\tunit:DefPathHash(3):g\nR\tfile:6\tunit:DefPathHash(3):g\tfile:8\tlib:DefPathHash(4):same\tu8\n";
        fs::write(a.path().join(name), same)?;
        fs::write(b.path().join(name), same.replace("Hash(4)", "Hash(5)"))?;
        assert!(compare(a.path(), b.path(), &[]).is_err());
        fs::write(a.path().join(name), format!("D\tfile:2\tf\n{keep}"))?;
        for other in [
            keep.replace("file:8\tlib:method", "file:8\tlib:other"),
            keep.replace("::<u8>", "::<u16>"),
            format!("{keep}D\tfile:7\th\n"),
        ] {
            fs::write(b.path().join(name), other)?;
            assert!(compare(a.path(), b.path(), &cuts).is_err());
        }
        Ok(())
    }

    #[test]
    fn inventory_distinguishes_references_from_local_and_external_emission() -> Result<()> {
        let scratch = tempfile::tempdir()?;
        let lib = "lib:DefPathHash(1):lib::export";
        let generic = "lib:DefPathHash(2):lib::generic";
        let latent = "lib:DefPathHash(3):lib::uncalled";
        let foreign = "app:DefPathHash(4):app::root";
        let trace = scratch.path().join("app.reach");
        fs::write(scratch.path().join("lib.reach"), format!("M\t{lib}\tfile:1\tfn export\n"))?;
        fs::write(
            &trace,
            format!(
                "M\t{generic}\tfile:2\tfn generic::<u8>\nM\t{generic}\tfile:2\tfn generic::<i8>\nR\tapp:1\t{foreign}\tapp:2\t{latent}\t\n"
            ),
        )?;
        let targets = ["lib".into()];
        let data = read(scratch.path(), &targets)?;
        let ev = &data["lib"];
        assert_eq!(ev.consumers["app"], BTreeSet::from([latent.into()]));
        assert_eq!(ev.emitted["lib"][lib], BTreeSet::from(["fn export".into()]));
        assert_eq!(ev.emitted["app"][generic], BTreeSet::from(["fn generic::<u8>".into(), "fn generic::<i8>".into()]));
        assert!(!ev.emitted["app"].contains_key(latent));
        assert_eq!(ev.mono_records, 3);
        fs::write(&trace, format!("M\t{generic}\tfile:2\n"))?;
        assert!(read(scratch.path(), &targets).is_err());
        Ok(())
    }

    #[test]
    fn function_pointer_and_instances_keep_the_method() -> Result<()> {
        let tmp = tempfile::tempdir()?;
        let path = tmp.path().join("lib.rs");
        let src = "impl<T> A<T> { fn take(self)->T { union Local{a:u8,b:u8} self.0 } }";
        fs::write(&path, src)?;
        let byte = src.find("take").unwrap();
        let owner = "lib:DefPathHash(1):A::<T>::take".to_string();
        let external = "lib:DefPathHash(1):lib::Renamed::<T>::take";
        assert_eq!(definition(&owner)?, definition(external)?);
        let mut data = Evidence::default();
        data.defs.insert(path.to_str().unwrap().into(), vec![(byte, owner.clone())]);
        assert_eq!(plan(tmp.path(), &data)?.len(), 1);
        data.references.entry(definition(external)?.into()).or_default().insert("caller:1".into());
        assert!(plan(tmp.path(), &data)?.is_empty());
        data.references.clear();
        data.instances.insert(definition(external)?.into());
        assert!(plan(tmp.path(), &data)?.is_empty());
        Ok(())
    }

    #[test]
    fn implicit_uses_and_compile_time_obligations() -> Result<()> {
        let tmp = tempfile::tempdir()?;
        let repo = tmp.path();
        let src = repo.join("support/src");
        fs::create_dir_all(&src)?;
        fs::create_dir(repo.join("src"))?;
        fs::write(
            repo.join("Cargo.toml"),
            "[package]\nname='consumer'\nversion='1.0.0'\nedition='2024'\n[workspace]\nexclude=['support']\n[dependencies]\nsupport={path='support'}\n[features]\nextra=['support/extra']\n",
        )?;
        fs::write(repo.join("src/main.rs"), "fn main(){support::go();}")?;
        fs::write(
            repo.join("support/Cargo.toml"),
            "[package]\nname='support'\nversion='1.0.0'\nedition='2024'\n[features]\nextra=[]\n",
        )?;
        let file = src.join("lib.rs");
        let program = r#"
#[derive(Debug)]
struct Diagnostic<T>(T);
fn attempt<T:FnOnce()+std::panic::UnwindSafe>(f:T){let _=std::panic::catch_unwind(f);}
mod shadow { pub fn catch_unwind<T>(_:T){} }
pub fn failure_handling(){
    use std::panic::{catch_unwind as capture,resume_unwind as resume};
    let _=capture(||0);
    let _=resume as fn(Box<dyn std::any::Any+Send>)->!;
}
fn unrelated<T>(v:T){shadow::catch_unwind(v);}
pub unsafe fn clear(name: &str){unsafe {std::env::remove_var(name)};}
pub unsafe fn assign(name: &str){unsafe {std::env::set_var(name, "x")}}
mod local { pub fn remove_var(_: &str) {} }
unsafe fn different(name: &str){unsafe {local::remove_var(name)};}
#[unsafe(no_mangle)]
pub unsafe fn exported(name: &str){unsafe {std::env::remove_var(name)};}
struct A<T>(T);
impl<T> A<T>{
    fn keep(&self){union Bits{n:u8,b:u8}}
    fn via_macro(&self){union Bits{n:u8,b:u8}}
    fn via_drop(&self){union Bits{n:u8,b:u8}}
    fn via_trait(&self){union Bits{n:u8,b:u8}}
    const fn initial()->u8 {union Bits{n:u8,b:u8} 2}
    fn unused(&self){union Bits{n:u8,b:u8}}
}
impl<T> Drop for A<T>{fn drop(&mut self){self.via_drop();}}
impl<T> core::ops::Not for &A<T>{type Output=();fn not(self){self.via_trait();}}
trait Required<U:?Sized>{fn marker(&self);}
impl<T> Required<str> for A<T>{fn marker(&self){}}
fn bound<T:Required<str>>(){}
static VALUE:u8=A::<u8>::initial();
static POINTER:fn(&A<u8>)=A::keep;
macro_rules! touch{($a:expr)=>{$a.via_macro()}}
pub fn go(){
    let a=A(VALUE);
    POINTER(&a);
    touch!(a);
    !&a;
    bound::<A<u8>>();
    #[cfg(feature="extra")] {
        a.unused();
        let _ = (clear as unsafe fn(&str), assign as unsafe fn(&str));
        attempt(|| println!("{:?}",Diagnostic(VALUE)));
    }
}
"#;
        fs::write(&file, program)?;
        assert!(Command::new("cargo").current_dir(repo).arg("generate-lockfile").status()?.success());
        let driver = repo.join("driver");
        build_wrapper(&driver)?;
        let before = repo.join("before");
        trace(repo, &driver, &before, "consumer", &[])?;
        let mut handling = unwind::Uses::default();
        let data = read_observed(&before, &["support".into()], records(&before)?, &mut handling)?;
        let cuts = plan(&src, &data["support"])?;
        assert_eq!(cuts.len(), 6, "{cuts:?}");
        let inputs: Value = serde_json::from_slice(&fs::read(before.join("units.json"))?)?;
        let report = handling.report(&inputs["units"], &BTreeSet::from(["support".into()]), &cuts)?;
        assert_eq!(report["unwinding_references"], 2, "{report}");
        assert_eq!(report["removed_references"], 1);
        let refs = &report["units"]["support"]["references"];
        assert_eq!(refs[0]["operation"], "catch_unwind");
        assert_eq!(refs[1]["operation"], "resume_unwind");
        assert!(refs[1]["owner"].as_str().unwrap().ends_with(":failure_handling"));
        for name in [":clear", ":assign"] {
            assert!(cuts.iter().any(|c| c.reason == MUTATE_ENV && c.owners[0].ends_with(name)));
        }
        assert!(cuts.iter().any(|c| c.reason == DEBUG));
        assert!(cuts.iter().any(|c| c.reason == UNWIND && c.owners[0].ends_with(":attempt")));
        assert!(cuts.iter().any(|c| c.owners.iter().any(|o| o.ends_with("::unused"))));
        assert!(cuts.iter().any(|c| c.reason == "unsized trait argument"));
        let reduced = repo.join("reduced");
        overlay(&reduced, &cuts)?;
        let error = trace(repo, &driver, &reduced, "consumer", &[]).unwrap_err();
        assert!(format!("{error:#}").contains("Required<str>"), "{error:#}");
        let extra = repo.join("extra");
        trace(repo, &driver, &extra, "consumer", &["--features=extra".into()])?;
        let data = read(&extra, &["support".into()])?;
        assert_eq!(plan(&src, &data["support"])?.len(), 1);
        assert!(compare(&before, &extra, &[]).unwrap_err().to_string().contains("configuration"));
        // Same leaf name and same call site, different definition.
        let mut changed = String::from(program);
        changed.push_str("mod left{pub fn same(){}} mod right{pub fn same(){}} fn f(){left ::same();}");
        fs::write(&file, &changed)?;
        let left = repo.join("left");
        trace(repo, &driver, &left, "consumer", &[])?;
        let right = repo.join("right");
        // Exercise the reference comparison after source authentication.
        // Editing the original file would be rejected by the earlier
        // unit fingerprint check without exercising resolution at all.
        let staged = right.join("overlay").join(file.canonicalize()?.strip_prefix("/")?);
        fs::create_dir_all(staged.parent().unwrap())?;
        fs::write(&staged, changed.replace("left ::same", "right::same"))?;
        trace(repo, &driver, &right, "consumer", &[])?;
        let error = compare(&left, &right, &[]).unwrap_err();
        assert!(error.to_string().contains("different compiler record"), "{error:#}");
        fs::write(repo.join("src/lib.rs"), "")?;
        assert!(expected(repo, "consumer", &[]).unwrap_err().to_string().contains("duplicate target crate name"));
        Ok(())
    }

    #[test]
    fn compiler_checks_closed_binary() -> Result<()> {
        sample(false)
    }
    #[test]
    #[ignore = "requires Rattle"]
    fn application_probe() -> Result<()> {
        sample(true)
    }
    fn sample(probe: bool) -> Result<()> {
        let tmp = tempfile::tempdir()?;
        let root = tmp.path();
        let app = root.join("app");
        let dep = root.join("support");
        for d in [&app, &dep] {
            fs::create_dir_all(d.join("src"))?;
        }
        fs::write(
            app.join("Cargo.toml"),
            "[package]\nname='sample'\nversion='1.0.0'\nedition='2024'\n[workspace]\n[dependencies]\nsupport={path='../support'}",
        )?;
        fs::write(dep.join("Cargo.toml"), "[package]\nname='support'\nversion='1.0.0'\nedition='2024'\n")?;
        let src = r#"
pub struct Slot<T>(pub T);
impl<T> Slot<T>{
  pub fn spare(self)->T { union Bits{a:u8,b:u8} self.0 }
  pub fn keep(self)->T { self.0 }
}
#[cfg(unix)]
mod file_descriptors {
    use super::Slot;
    use std::os::unix::io::{AsRawFd, RawFd};
    impl<T: AsRawFd> AsRawFd for Slot<T> {
        fn as_raw_fd(&self) -> RawFd { self.0.as_raw_fd() }
    }
}
"#;
        let src = if probe {
            src.to_owned()
        } else {
            // Include a multibyte prefix and CRLF inside and outside
            // the cuts. Both the call sites and later items must keep
            // their byte offsets in the compiler's original source.
            format!("// é\n{src}")
                .replace("keep(self)->T { self", "keep(self)->T { union Bits{a:u8,b:u8} self")
                .replace('\n', "\r\n")
        };
        fs::write(dep.join("src/lib.rs"), &src)?;
        fs::write(
            app.join("src/main.rs"),
            "use support::Slot; fn main(){let f:fn(Slot<u8>)->u8=Slot::keep;assert_eq!(f(Slot(3)),3);}",
        )?;
        assert!(Command::new("cargo").current_dir(&app).arg("generate-lockfile").status()?.success());
        let wrapper = root.join("driver");
        build_wrapper(&wrapper)?;
        let before = root.join("before");
        let after = root.join("after");
        let flags = ["--bin".into(), "sample".into()];
        if probe {
            let capture = |dir: &Path| trace_for(&app, &wrapper, dir, "sample", &flags, &["support".into()]);
            capture(&before)?;
            return evaluate(
                &app,
                "sample",
                &["support".into()],
                &["--bin".into(), "sample".into()],
                (&before, &after),
                &root.join("reports"),
                capture,
            );
        }
        // A fresh build script sees the same timestamp in each
        // comparison. Check the actual output in both target dirs.
        fs::write(
            dep.join("build.rs"),
            r#"
            fn main(){
                let out=std::path::PathBuf::from(std::env::var_os("OUT_DIR").unwrap());
                std::fs::write(out.join("stamp"),std::env::var("SOURCE_DATE_EPOCH").unwrap()).unwrap();
            }
        "#,
        )?;
        let confirm_stamp = |dir: &Path| -> Result<()> {
            let units: Value = serde_json::from_slice(&fs::read(dir.join("units.json"))?)?;
            let script = BufReader::new(fs::File::open(dir.join("cargo.jsonl"))?)
                .lines()
                .map(|line| Ok(serde_json::from_str::<Value>(&line?)?))
                .collect::<Result<Vec<_>>>()?
                .into_iter()
                .find(|v| v["reason"] == "build-script-executed")
                .context("missing build script")?;
            let path = Path::new(script["out_dir"].as_str().context("missing script output")?);
            assert_eq!(units["source_date_epoch"], fs::read_to_string(path.join("stamp"))?);
            assert!(units["units"]["support"]["build_inputs"]["build_script"]["out_dir_sha256"].is_string());
            Ok(())
        };
        trace(&app, &wrapper, &before, "sample", &flags)?;
        confirm_stamp(&before)?;
        let data = read(&before, &["support".into()])?;
        let consumers = &data["support"].consumers;
        assert_eq!(consumers.len(), 1);
        assert!(consumers["sample"].iter().any(|n| n.ends_with("::keep")));
        assert!(!consumers["sample"].iter().any(|n| n.ends_with("::spare")));
        let cuts = plan(&dep.join("src"), &data["support"])?;
        assert_eq!(cuts.len(), 2);
        assert!(cuts[0].owners[0].ends_with("::spare"));
        assert!(cuts[1].owners[0].ends_with("::as_raw_fd"));
        overlay(&after, &cuts)?;
        let masked =
            fs::read_to_string(after.join("overlay").join(dep.join("src/lib.rs").canonicalize()?.strip_prefix("/")?))?;
        assert_eq!(masked.len(), src.len());
        assert_eq!(masked.matches("\r\n").count(), src.matches("\r\n").count());
        assert_eq!(masked.find("pub fn keep"), src.find("pub fn keep"));
        assert!(!masked.contains("fn spare"));
        trace(&app, &wrapper, &after, "sample", &flags)?;
        confirm_stamp(&after)?;
        let result = compare(&before, &after, &cuts)?;
        assert_eq!(result["units"], 2);
        assert_eq!(fs::read_to_string(dep.join("src/lib.rs"))?, src);

        // The same wrapper with an actual OS trait call must keep the impl.
        fs::write(
            app.join("src/main.rs"),
            r#"
use std::os::unix::io::AsRawFd;
fn main() {
    let stream = support::Slot(std::io::stdout());
    assert_eq!(stream.as_raw_fd(), stream.0.as_raw_fd());
}"#,
        )?;
        let active = root.join("active");
        trace(&app, &wrapper, &active, "sample", &flags)?;
        let data = read(&active, &["support".into()])?;
        let cuts = plan(&dep.join("src"), &data["support"])?;
        assert!(!cuts.iter().any(|c| c.owners.iter().any(|n| n.ends_with("::as_raw_fd"))));
        fs::write(
            app.join("src/main.rs"),
            r#"
use core::arch::x86_64::_mm256_setzero_si256 as zero;
use std::is_x86_feature_detected as detect;
unsafe extern "C" { fn external(); }
core::arch::global_asm!("nop");
#[target_feature(enable="avx2")]
fn vector() { std::hint::black_box(zero()); }
#[cfg(any())]
#[target_feature(enable="avx512f")]
fn inactive() {}
fn main() {
    if detect!("avx2") { unsafe { vector(); } }
    unsafe { core::arch::asm!("nop"); external(); }
}
"#,
        )?;
        let inventory = root.join("survey");
        fs::create_dir(&inventory)?;
        fs::write(inventory.join("inventory"), "")?;
        trace(&app, &wrapper, &inventory, "sample", &flags)?;
        let survey = platform::read(&inventory)?;
        for kind in ["asm", "global-asm", "detection", "foreign", "core-arch", "definition", "feature-reference"] {
            assert!(survey["totals"][kind].as_u64().is_some_and(|n| n > 0), "missing {kind}: {survey}");
        }
        let sample = &survey["units"]["sample"];
        assert!(sample["backend_features"].as_array().unwrap().contains(&json!("sse2")));
        assert!(!sample.to_string().contains("inactive"));
        let vector = sample["owners"].as_object().unwrap().iter().find(|(k, _)| k.ends_with(":vector")).unwrap().1;
        assert!(vector.to_string().contains("avx2:Enabled"));
        assert_eq!(vector["emitted_by"], json!(["sample"]));
        Ok(())
    }

    #[test]
    #[ignore = "requires the Rattle compiler and prebuilt interfaces"]
    fn language_probes() -> Result<()> {
        let (root, tools) = crate::staging::workspace()?;
        let tmp = tempfile::tempdir()?;
        let mut graph = Graph::new();
        let mut labels = BTreeMap::new();
        for name in ["atomics", "cell", "views", "target", "generic", "mutable"] {
            let src = Path::new(env!("CARGO_MANIFEST_DIR")).join(format!("fixtures/reach/{name}.rs"));
            let test = tmp.path().join(name);
            ensure!(
                Command::new("rustc")
                    .args(["--edition=2024", "--test"])
                    .arg(&src)
                    .arg("-o")
                    .arg(&test)
                    .status()?
                    .success(),
                "Rust fixture failed"
            );
            ensure!(Command::new(test).status()?.success(), "Rust test failed");
            let stage = tempfile::tempdir_in(&root)?;
            fs::create_dir(stage.path().join("src"))?;
            fs::copy(src, stage.path().join("src/lib.rs"))?;
            let id = format!("case_{name}");
            labels.insert(id.clone(), crate::emit::publish(&root, &id, stage)?);
            graph.insert(id, Package { edition: "2024".into(), ..Default::default() });
        }
        let mut order = graph::order(&graph);
        graph.insert(
            "unsupported".into(),
            Package { blockers: BTreeSet::from(["missing input".into()]), ..Default::default() },
        );
        graph
            .insert("dependent".into(), Package { deps: BTreeSet::from(["unsupported".into()]), ..Default::default() });
        order.extend(["unsupported".into(), "dependent".into()]);
        assert!(crate::probe::run(&root, &tools, &graph, &order, &labels, tmp.path()).is_err());
        let results: Value = serde_json::from_reader(fs::File::open(tmp.path().join("probes.json"))?)?;
        for name in order {
            if name == "unsupported" {
                assert_eq!(results[&name]["stage"], "generation");
                assert_eq!(results[&name]["diagnostic"][0], "missing input");
            } else if name == "dependent" {
                assert_eq!(results[&name]["stage"], "blocked");
            } else if matches!(name.as_str(), "case_target" | "case_mutable") {
                assert!(results[&name]["diagnostic"][0].as_str().unwrap().contains("no size"));
            } else {
                assert_eq!(results[&name]["stage"], "passed MIR");
            }
        }
        Ok(())
    }
}

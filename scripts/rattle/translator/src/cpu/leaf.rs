//! Preserve a private byte-slice kernel as Rust when the backend cannot
//! express its target contract. The only code on the other side of the
//! import is the original module and a generated unsafe forwarding call.
use crate::{graph::Package, reports::digest_bytes, resolve::Resolver, storage::at};
use anyhow::{Context, Result, ensure};
use serde_json::{Value, json};
use std::{
    collections::BTreeSet,
    fs,
    path::{Path, PathBuf},
};
use syn::{Item, Visibility, spanned::Spanned, visit::Visit};

mod guard;
mod native;
#[cfg(test)]
mod tests;
pub(crate) const MANIFEST: &str = "native-module.json";

struct Kernel {
    module: String,
    name: String,
    feature: String,
    owner: String,
    original: String,
}

fn ident(name: &str) -> bool {
    name.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_')
        && name.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
}

#[derive(Default)]
struct Contextual(bool);
impl<'ast> Visit<'ast> for Contextual {
    fn visit_attribute(&mut self, _: &syn::Attribute) {
        self.0 = true;
    }
    fn visit_item(&mut self, _: &syn::Item) {
        self.0 = true;
    }
    fn visit_macro(&mut self, _: &syn::Macro) {
        self.0 = true;
    }
}

impl Kernel {
    fn select(src: &Path, p: &Package, records: &str) -> Result<Option<Self>> {
        let mut features = records.lines().filter(|l| l.starts_with("cpu_features\t"));
        let Some(row) = features.next() else { return Ok(None) };
        let fields = row.split('\t').collect::<Vec<_>>();
        let ["cpu_features", lo, hi, "false", owner, feature] = fields.as_slice() else { return Ok(None) };
        // Never replace an ordinary unsafe function already handled by the
        // baseline rules, or hide a second unsupported target annotation.
        if features.next().is_some() || !matches!(*feature, "avx2" | "ssse3" | "avx512f") {
            return Ok(None);
        }
        let parts = owner.split("::").collect::<Vec<_>>();
        let ["", module, name] = parts.as_slice() else { return Ok(None) };
        if !ident(module) || !ident(name) {
            return Ok(None);
        }
        let (file, start) = at(src, lo)?;
        let (other, end) = at(src, hi)?;
        let relative = format!("{module}.rs");
        if file != src.join(&relative) || file != other || *module == "lib" {
            return Ok(None);
        }
        let original = fs::read_to_string(&file)?;
        let cargo = p.cargo_source.as_ref().unwrap_or(&p.src).join(&relative);
        ensure!(original == fs::read_to_string(cargo)?, "native module differs from Cargo source");
        let tree = syn::parse_file(&original)?;
        let mut functions = tree.items.iter().filter_map(|item| match item {
            Item::Fn(f) => Some(f),
            _ => None,
        });
        let Some(f) = functions.next() else { return Ok(None) };
        ensure!(
            tree.attrs.is_empty()
                && tree.shebang.is_none()
                && functions.next().is_none()
                && tree.items.iter().all(|i| matches!(i, Item::Fn(_))
                    || matches!(i,Item::Use(u)
                if matches!(u.vis, Visibility::Inherited) && u.attrs.is_empty()
                && matches!(&u.tree,syn::UseTree::Path(path) if path.ident=="core" || path.ident=="std"))),
            "native module needs one function and private standard imports"
        );
        let signature = &f.sig;
        ensure!(
            matches!(&f.vis,Visibility::Restricted(v) if v.in_token.is_none() && v.path.is_ident("super"))
                && signature.ident == *name
                && signature.unsafety.is_none()
                && signature.constness.is_none()
                && signature.asyncness.is_none()
                && signature.abi.is_none()
                && signature.variadic.is_none()
                && signature.generics.params.is_empty()
                && signature.generics.where_clause.is_none()
                && signature.inputs.len() == 2
                && signature.inputs.iter().all(|param| matches!(param,
                syn::FnArg::Typed(t) if t.attrs.is_empty() && matches!(&*t.ty,syn::Type::Reference(r)
                    if r.lifetime.is_none() && matches!(&*r.elem,syn::Type::Slice(s)
                    if matches!(&*s.elem,syn::Type::Path(p) if p.path.is_ident("u8"))))))
                && matches!(signature.output, syn::ReturnType::Default),
            "native module needs a private, plain byte-slice signature"
        );
        let attrs = f.attrs.iter().filter(|a| !a.path().is_ident("doc")).collect::<Vec<_>>();
        ensure!(
            attrs.len() == 1 && attrs[0].span().byte_range() == (start..end),
            "unrecognized native module attributes"
        );
        super::verify_attr(original.get(start..end).context("missing native feature annotation")?, feature)?;
        let mut contextual = Contextual::default();
        contextual.visit_block(&f.block);
        ensure!(!contextual.0, "native module contains a macro, attribute or nested item");
        Ok(Some(Self {
            module: module.to_string(),
            name: name.to_string(),
            feature: feature.to_string(),
            owner: owner.to_string(),
            original,
        }))
    }

    fn file(&self) -> String {
        format!("{}.rs", self.module)
    }
    fn signature(&self) -> String {
        format!("{}(output: &mut [u8], input: &[u8])", self.name)
    }
    fn import(&self) -> String {
        format!("unsafe extern \"Rust\" {{\n    pub(super) fn {};\n}}\n", self.signature())
    }
}

#[derive(PartialEq, Eq)]
struct Evidence {
    calls: BTreeSet<(PathBuf, usize, String)>,
    body: String,
    clients: String,
}

fn evidence(src: &Path, kernel: &Kernel, text: &str) -> Result<Evidence> {
    let (header, mir) = text.split_once("module-complete\n").context("unresolved private byte-slice function")?;
    let (body, clients) = mir.split_once("callers\n").context("missing native module callers")?;
    let mut lines = header.lines();
    let file = lines.next().and_then(|l| l.strip_prefix("source\t")).context("missing native function")?;
    ensure!(at(src, file)?.0 == src.join(kernel.file()), "native definition in unexpected file");
    let mut calls = BTreeSet::new();
    for row in lines {
        let fields = row.split('\t').collect::<Vec<_>>();
        let ["call", "true", owner, site] = fields.as_slice() else {
            anyhow::bail!("native function escapes or is called from an expansion");
        };
        let (file, byte) = at(src, site)?;
        let relative = file.strip_prefix(src)?.to_owned();
        ensure!(calls.insert((relative, byte, owner.to_string())), "ambiguous native function call");
    }
    ensure!(!calls.is_empty() && !clients.is_empty(), "missing direct native calls");
    Ok(Evidence { calls, body: body.into(), clients: clients.into() })
}

pub(crate) struct Plan {
    kernel: Kernel,
    host: native::Native,
    checked: [Evidence; 2],
}

pub(crate) fn stage(src: &Path, id: &str, p: &Package, r: &Resolver<'_>, records: &str) -> Result<Option<Plan>> {
    let Some(kernel) = Kernel::select(src, p, records)? else { return Ok(None) };
    let inspect = |test| -> Result<Evidence> {
        let discovered = r.discover_mode(id, p, src, test)?;
        ensure!(
            Kernel::select(src, p, &discovered)?
                .is_some_and(|k| k.owner == kernel.owner && k.feature == kernel.feature),
            "native target changes under cfg(test)"
        );
        let checked = evidence(src, &kernel, &r.cpu_module(id, p, src, test, &kernel.owner)?)?;
        guard::check(src, &kernel, &discovered, &checked)?;
        Ok(checked)
    };
    let mut checked = [inspect(false)?, inspect(true)?];
    let host = native::stage(src.parent().context("missing native package root")?, id, p, r, &kernel)?;
    for item in &mut checked {
        ensure!(item.body == host.body, "native module MIR differs from the Cargo module");
        item.body.clear();
    }
    // This source is for rustc only. Running the remaining validators on
    // the import keeps them from adapting the retained Rust implementation.
    fs::write(src.join(kernel.file()), kernel.import())?;
    let plan = Plan { kernel, host, checked };
    plan.verify(src, id, p, r)?;
    Ok(Some(plan))
}

impl Plan {
    fn verify(&self, src: &Path, id: &str, p: &Package, r: &Resolver<'_>) -> Result<()> {
        ensure!(
            fs::read_to_string(src.join(self.kernel.file()))? == self.kernel.import(),
            "native import changed after staging"
        );
        for (test, original) in [false, true].into_iter().zip(&self.checked) {
            let rows = r.cpu_module(id, p, src, test, &self.kernel.owner)?;
            ensure!(
                evidence(src, &self.kernel, &rows)? == *original,
                "native module changed a caller or call site, test={test}"
            );
        }
        Ok(())
    }

    pub(crate) fn publish(
        self,
        src: &Path,
        id: &str,
        p: &Package,
        r: &Resolver<'_>,
    ) -> Result<(String, String, Value)> {
        self.verify(src, id, p, r)?;
        let root = src.parent().context("missing package for native module")?;
        ensure!(root.join(super::MANIFEST).is_file(), "native module missing run-time detector");
        let Self { kernel, mut host, checked } = self;
        if let Some(key) = host.report["dependency"]["package"].as_str() {
            host.report["dependency"]["native_only"] = r.native_edge(id, p, src, key)?;
        }
        let path = src.join(kernel.file());
        let target = path.with_extension("rt");
        ensure!(!target.try_exists()?, "native import already exists");
        let code = format!("#[rust_path = \"{}\"]\n{}", host.name, kernel.import());
        fs::write(&target, &code)?;
        fs::remove_file(&path)?;
        ensure!(
            host.report["host_sha256"] == crate::emit::hash(&root.join("cpu_host"))?,
            "native module changed after validation"
        );
        if !host.report["dependency"].is_null() {
            ensure!(
                host.report["dependency"]["host_sha256"] == crate::emit::hash(&root.join("cpu_dep"))?,
                "native dependency changed after validation"
            );
        }
        let configurations=[false,true].into_iter().zip(checked).map(|(test,ev)|{
            json!({"test":test,"calls":ev.calls,"caller_mir_sha256":digest_bytes(ev.clients.as_bytes())})
        }).collect::<Vec<_>>();
        let edit = json!({
            "rule":"native target feature module","classification":"foreign",
            "file":kernel.file(),"owner":kernel.owner,"feature":kernel.feature,
            "source_sha256":digest_bytes(kernel.original.as_bytes()),"import_sha256":digest_bytes(code.as_bytes()),
            "host":host.report,"configurations":configurations,
            "verification":"Original Rust source retained. Isolated kernel and direct caller MIR checked under library and test configurations.",
            "limit":"Mixed build. The Rust implementation, target-feature preconditions and Rattle Rust ABI require review. No proof of the imported function."
        });
        crate::save_json(&root.join(MANIFEST), &edit)?;
        Ok((host.rules, format!("    rust_deps = [\":{}\"],\n", host.name), edit))
    }
}

// Restore the checked Rust body only in a private copy for subsequent
// rustc queries on the published crate. Never substitute it for Rattle.
pub(crate) fn restore(root: &Path, copy: &Path, p: &Package) -> Result<()> {
    let evidence: Value = serde_json::from_slice(&fs::read(root.join(MANIFEST))?)?;
    let name = evidence["file"].as_str().context("missing native module file")?;
    ensure!(name.strip_suffix(".rs").is_some_and(ident), "invalid native module name");
    let target = copy.join(name).with_extension("rt");
    let source = fs::read(root.join("cpu_host").join(name))?;
    ensure!(
        !copy.join(name).try_exists()?
            && source == fs::read(p.cargo_source.as_ref().unwrap_or(&p.src).join(name))?
            && evidence["source_sha256"] == digest_bytes(&source)
            && evidence["import_sha256"] == digest_bytes(&fs::read(&target)?),
        "changed native Rust control"
    );
    fs::remove_file(target)?;
    fs::write(copy.join(name), source)?;
    Ok(())
}

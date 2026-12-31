//! Preserve the pointer-register form of direct Linux system calls.
//! Require agreement between rustc's lowered operands and the exact source
//! accepted by the generated macro. The Rust comparison still uses asm!.
use crate::{graph::Package, reports::digest_bytes, resolve::Resolver, storage::at};
use anyhow::{Context, Result, ensure};
use serde_json::{Value, json};
use std::{
    collections::BTreeMap,
    fs,
    path::{Path, PathBuf},
};
use syn::{spanned::Spanned, visit::Visit};
pub(super) mod barrier;
mod form;
mod native;
use form::Form;
#[cfg(test)]
mod tests;

pub const NAME: &str = "rt_linux";
pub const MANIFEST: &str = "linux-dependency.json";
pub const REFERENCE: &str = "pub use ::core::arch::asm;\n";

pub(super) fn candidate(records: &str) -> bool {
    records.lines().any(|s| s.starts_with("linux_import\t"))
        && records.lines().any(|s| s.starts_with("linux_asm\t") && !s.contains("\tunsupported\t"))
}

#[derive(Default, Debug, PartialEq, Eq)]
struct Sites {
    import: Option<usize>,
    calls: BTreeMap<usize, Form>,
}

fn inventory(src: &Path, facts: &str) -> Result<BTreeMap<PathBuf, Sites>> {
    let mut files = BTreeMap::<PathBuf, Sites>::new();
    for row in facts.lines().filter(|l| l.starts_with("linux_")) {
        let fields = row.split('\t').collect::<Vec<_>>();
        let site = fields.get(1).context("missing Linux assembly site")?;
        let (file, n) = at(src, site)?;
        let info = files.entry(file).or_default();
        match fields.as_slice() {
            ["linux_import", _, "false"] => {
                ensure!(info.import.replace(n).is_none(), "multiple assembly bindings in {site}")
            }
            ["linux_asm", _, mode, count] => {
                let count = count.parse::<usize>()?;
                let form = Form::all()
                    .find(|f| f.mode() == *mode && f.count == count)
                    .with_context(|| format!("unsupported assembly operands at {site}"))?;
                ensure!(info.calls.insert(n, form).is_none(), "duplicate assembly at {site}");
            }
            _ => anyhow::bail!("unsupported or public assembly binding at {site}"),
        }
    }
    ensure!(
        !files.is_empty() && files.values().all(|s| s.import.is_some() && !s.calls.is_empty()),
        "assembly needs a private import and direct calls in the same source file"
    );
    Ok(files)
}

#[derive(Default)]
struct Items<'a> {
    imports: BTreeMap<usize, &'a syn::ItemUse>,
    macros: BTreeMap<usize, &'a syn::Macro>,
}
impl<'a> Visit<'a> for Items<'a> {
    fn visit_item_use(&mut self, item: &'a syn::ItemUse) {
        self.imports.insert(item.use_token.span.byte_range().start, item);
    }
    fn visit_macro(&mut self, m: &'a syn::Macro) {
        self.macros.insert(m.path.span().byte_range().start, m);
    }
}

fn rewrite(src: &Path, files: BTreeMap<PathBuf, Sites>) -> Result<Vec<Value>> {
    let mut edits = Vec::new();
    for (file, sites) in files {
        let path = file.strip_prefix(src)?;
        let mut code = fs::read_to_string(&file)?;
        let parsed = syn::parse_file(&code)?;
        let mut items = Items::default();
        items.visit_file(&parsed);
        let pos = sites.import.context("assembly import missing")?;
        let item = items.imports.get(&pos).context("assembly import outside source")?;
        ensure!(
            matches!(item.vis, syn::Visibility::Inherited) && item.attrs.is_empty(),
            "expected a private direct assembly import"
        );
        let range = item.tree.span().byte_range();
        let start = item.leading_colon.as_ref().map(|op| op.span().byte_range().start).unwrap_or(range.start);
        let replacement = match &code[start..range.end] {
            "core::arch::asm" => "::rt_linux::asm",
            "::core::arch::asm" => "::rt_linux  ::asm",
            _ => anyhow::bail!("expected an explicit core::arch::asm import in {path:?}"),
        };
        ensure!(replacement.len() == range.end - start, "assembly import moved source locations");
        let mut calls = Vec::new();
        for (byte, form) in sites.calls {
            let mac = items.macros.get(&byte).context("assembly outside a direct call")?;
            form.check(mac).with_context(|| format!("unsupported system call syntax in {path:?} at {byte}"))?;
            calls.push(json!({"byte":byte,"mode":form.mode(),"arguments":form.count,"symbol":form.symbol()}));
        }
        code.replace_range(start..range.end, replacement);
        syn::parse_file(&code)?;
        fs::write(&file, code)?;
        edits.push(json!({"path":path,"import":pos,"calls":calls}));
    }
    Ok(edits)
}

pub fn apply(root: &Path, src: &Path, id: &str, p: &Package, r: &Resolver<'_>) -> Result<(String, Value)> {
    ensure!(p.edition != "2015", "system call import needs an extern prelude");
    let inspect = |test| inventory(src, &r.discover_mode(id, p, src, test)?);
    let sites = inspect(false)?;
    ensure!(sites == inspect(true)?, "system call inventory differs under cfg(test)");
    let files = r.check_facade(id, p, src, (NAME, REFERENCE), || rewrite(src, sites))?;
    let (label, archive) = native::publish(root)?;
    let change = json!({
        "rule":"Linux register system calls","classification":"foreign","library":label,
        "fixed_width":true,"files":files,"archive":archive,"rust_facade_sha256":digest_bytes(REFERENCE.as_bytes()),
        "verification":"Qualified Rust MIR in library and test modes using the original assembly. The extracted object is checked separately.",
        "limit":"Linux x86-64, mutable pointer operands only. Preserves raw results. Adds a System V call and does not expose readonly or flag preservation to Rattle. The program still needs review of each system call and its safety conditions.",
    });
    crate::save_json(&src.parent().context("missing library root")?.join(MANIFEST), &change)?;
    Ok((label, change))
}

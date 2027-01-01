//! Supply missing slice and vector operations in the Rust dialect. Rust
//! still selects its own inherent operations. Rattle selects the local
//! extension at precisely those expressions. No receiver is duplicated.
use crate::{graph::Package, reports::digest_bytes, resolve::Resolver, storage::at, support, test_scope::modules};
use anyhow::{Context, Result, bail, ensure};
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::Path,
};
use syn::{spanned::Spanned, visit::Visit};

pub mod parts;
#[cfg(test)]
mod tests;

pub const NAME: &str = "rt_initialized";
pub const MANIFEST: &str = "initialized-methods.json";
// The exact same Rust-dialect source is used by both compilers.
pub const SOURCE: &str = include_str!("slice.rs");
const IMPORT: &str = "#[expect(unused_imports)] use ::rt_initialized::InitializedSlice as _; ";

pub fn candidate(rows: &str) -> bool {
    rows.lines().any(|s| s.starts_with("initialized_method\t") || s.starts_with("initialized_refuse\t"))
}

fn read(src: &Path, rows: &str) -> Result<modules::Sites<String>> {
    let mut sites = modules::Sites::new();
    for line in rows.lines().filter(|s| s.starts_with("initialized_method\t") || s.starts_with("initialized_refuse\t"))
    {
        let fields = line.split('\t').collect::<Vec<_>>();
        let [kind, at_byte, method @ ("assume_init_mut" | "assume_init_ref")] = fields.as_slice() else {
            bail!("invalid initialized slice method")
        };
        ensure!(
            *kind == "initialized_method",
            "unsupported receiver, const context or expansion for slice {method} at {at_byte}"
        );
        let (path, byte) = at(src, at_byte)?;
        ensure!(sites.entry(path).or_default().insert(byte, method.to_string()).is_none(), "ambiguous slice call");
    }
    Ok(sites)
}

// Import only into the innermost block that contains the call. Insert
// before the first statement so the block's inner attributes stay first.
struct Scope<'a> {
    expected: &'a BTreeMap<usize, String>,
    first: Option<usize>,
    found: BTreeMap<usize, usize>,
}

impl<'a> Visit<'a> for Scope<'_> {
    fn visit_block(&mut self, block: &'a syn::Block) {
        let old = self.first;
        self.first = block.stmts.first().map(|stmt| stmt.span().byte_range().start);
        syn::visit::visit_block(self, block);
        self.first = old;
    }

    fn visit_expr_method_call(&mut self, call: &'a syn::ExprMethodCall) {
        let byte = call.method.span().byte_range().start;
        if let Some(name) = self.expected.get(&byte)
            && call.method == name.as_str()
            && call.args.is_empty()
            && call.turbofish.is_none()
            && let Some(start) = self.first
            && start <= byte
        {
            self.found.insert(byte, start);
        }
        syn::visit::visit_expr_method_call(self, call)
    }
}

fn rewrite(src: &Path, sites: modules::Sites<String>, import: &str) -> Result<Vec<Value>> {
    let mut log = Vec::new();
    for (path, calls) in sites {
        let mut code = fs::read_to_string(&path)?;
        let mut scope = Scope { expected: &calls, first: None, found: BTreeMap::new() };
        scope.visit_file(&syn::parse_file(&code)?);
        ensure!(scope.found.keys().eq(calls.keys()), "expected direct method calls in blocks in {}", path.display());
        let mut imports = BTreeSet::new();
        for (byte, start) in scope.found {
            let method = &calls[&byte];
            ensure!(code.get(byte..byte + method.len()) == Some(method.as_str()), "method source mismatch");
            imports.insert(start);
            log.push(json!({"file":path.strip_prefix(src)?,"byte":byte,"method":method,"import_byte":start}));
        }
        for start in imports.into_iter().rev() {
            code.insert_str(start, import);
        }
        syn::parse_file(&code)?;
        fs::write(path, code)?;
    }
    ensure!(!log.is_empty(), "empty extension method plan");
    Ok(log)
}

// Each extension has its own import, evidence, support library, and
// manifest. They may be installed successively on the same package.
struct Extension {
    name: &'static str,
    source: &'static str,
    import: &'static str,
    manifest: &'static str,
    rule: &'static str,
    read: fn(&Path, &str) -> Result<modules::Sites<String>>,
    verification: &'static str,
    limit: &'static str,
}

impl Extension {
    fn install(&self, root: &Path, src: &Path, id: &str, p: &Package, r: &Resolver<'_>) -> Result<(String, Value)> {
        ensure!(p.edition != "2015", "{} imports require an extern prelude", self.rule);
        let inspect = |test| (self.read)(src, &r.discover_mode(id, p, src, test)?);
        let merged = modules::merge(src, id, p, r, inspect(false)?, inspect(true)?, self.rule)?;
        crate::script::check_locations(src)?;
        let sites = r.check_facade_inputs(id, p, src, (self.name, self.source), merged.inputs.as_ref(), || {
            rewrite(src, merged.sites, self.import)
        })?;
        let label = support::publish(root, self.name, self.source)?;
        let hash = digest_bytes(self.source.as_bytes());
        let info = json!({"library":label,"target":crate::graph::TARGET,
            "rust_facade_sha256":hash,"source_sha256":hash});
        crate::save_json(&src.parent().context("missing extension consumer")?.join(self.manifest), &info)?;
        for test in [false, true] {
            r.check_lints(id, p, src, test)?;
        }
        Ok((
            label,
            json!({
                "rule":self.rule,"classification":"experimental","support":info,
                "sites":sites,"separate":merged.separate,
                "verification":self.verification,"limit":self.limit
            }),
        ))
    }
}

pub fn apply(root: &Path, src: &Path, id: &str, p: &Package, r: &Resolver<'_>) -> Result<(String, Value)> {
    Extension {
        name: NAME, source: SOURCE, import: IMPORT, manifest: MANIFEST, read,
        rule: "initialized slice methods",
        verification: "Resolved inherent slice calls in rustc. The import leaves qualified Rust MIR unchanged in the library and tests.",
        limit: "Unsafe callers must have initialized the entire slice. The extension keeps its pointer, length, access and lifetime."
    }.install(root,src,id,p,r)
}

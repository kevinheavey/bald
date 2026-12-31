//! Preserve std::io::Error::last_os_error on the hosted GNU runtime.
//! Re-export the real Rust type as a control. The generated helper uses
//! a separate foreign call, which is never included in a checked verdict.
use crate::{
    bindings::Runtime, graph::Package, reports::digest_bytes, resolve::Resolver, standard::facade::Before, storage::at,
    test_scope::TestScope,
};
use anyhow::{Context, Result, bail, ensure};
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Path, PathBuf},
};
use syn::{spanned::Spanned, visit::Visit};

pub const NAME: &str = "rt_errno";
pub const MANIFEST: &str = "errno-dependency.json";
pub const REFERENCE: &str = "pub use ::std::io::Error;\n";
const SOURCE: &str = include_str!("errno/lib.rs");
const SYMBOL: &str = "__errno_location";
const CALL: &str = "::rt_errno::Error::last_os_error";

#[cfg(test)]
mod tests;

pub fn candidate(rows: &str) -> bool {
    rows.lines().any(|row| row.starts_with("errno_"))
}

type Sites = BTreeMap<PathBuf, BTreeSet<(usize, usize)>>;
fn sites(src: &Path, rows: &str) -> Result<Sites> {
    let mut sites = Sites::new();
    for row in rows.lines().filter(|r| r.starts_with("errno_")) {
        let parts = row.split('\t').collect::<Vec<_>>();
        match parts.as_slice() {
            ["errno_site", start, end] => {
                let (path, lo) = at(src, start)?;
                let (file, hi) = at(src, end)?;
                ensure!(
                    file == path && lo < hi && sites.entry(file).or_default().insert((lo, hi)),
                    "ambiguous OS error site {start}"
                );
            }
            ["errno_block", site] => bail!("unsupported OS error lookup at {site}"),
            _ => bail!("invalid errno discovery record"),
        }
    }
    Ok(sites)
}

#[derive(Default)]
struct Direct(BTreeSet<(usize, usize)>);
impl<'a> Visit<'a> for Direct {
    fn visit_expr_call(&mut self, e: &'a syn::ExprCall) {
        if e.args.is_empty()
            && e.attrs.is_empty()
            && let syn::Expr::Path(path) = &*e.func
            && path.qself.is_none()
            && path.attrs.is_empty()
            && path.path.segments.iter().all(|s| s.arguments.is_none())
            && path.path.segments.last().is_some_and(|s| s.ident == "last_os_error")
        {
            let range = path.span().byte_range();
            self.0.insert((range.start, range.end));
        }
        syn::visit::visit_expr_call(self, e);
    }
}

fn rewrite(src: &Path, sites: &Sites) -> Result<Vec<Value>> {
    let mut log = vec![];
    for (file, edits) in sites {
        let mut code = fs::read_to_string(file)?;
        let mut direct = Direct::default();
        direct.visit_file(&syn::parse_file(&code)?);
        ensure!(edits.is_subset(&direct.0), "OS error lookup must be a direct call outside macros");
        for &(lo, hi) in edits.iter().rev() {
            let before = code.get(lo..hi).context("invalid OS error span")?;
            ensure!(!before.contains(['\n', '\r', '/']), "multiline or commented OS error lookup");
            log.push(json!({"file":file.strip_prefix(src)?,"byte":lo,"before":before,"after":CALL}));
            code.replace_range(lo..hi, CALL);
        }
        fs::write(file, code)?;
    }
    Ok(log)
}

pub fn apply(root: &Path, src: &Path, id: &str, p: &Package, r: &Resolver<'_>, rows: &str) -> Result<(String, Value)> {
    ensure!(
        p.edition != "2015" && p.target_env.as_deref() == Some("gnu"),
        "OS error reads require the GNU target and extern prelude"
    );
    let found = sites(src, rows)?;
    let (other, _) = TestScope::inspect(id, p, r, || r.discover_mode(id, p, src, !p.test))?;
    let tests = other.context("OS error reads require test inputs")?;
    ensure!(!found.is_empty() && found == sites(src, &tests)?, "OS error sites change under cfg(test)");
    let mut files = vec![];
    crate::specialize::files(src, &mut files)?;
    for file in files {
        ensure!(!fs::read_to_string(file)?.contains(NAME), "errno helper name collision");
    }
    let runtime = Runtime::load()?;
    let export = runtime.symbol(SYMBOL)?;
    ensure!(export["ifunc"] == false && export["version"] == "GLIBC_2.2.5", "unexpected GNU errno symbol");
    let before = Before::capture(found.keys().cloned().collect(), id, p, src, r)?;
    let edits = rewrite(src, &found)?;
    let label = crate::support::publish_foreign(root, NAME, SOURCE)?;
    let support = json!({"library":label, "target":crate::graph::TARGET,
        "runtime_sha256":runtime.sha256, "symbol":SYMBOL, "export":export,
        "rust_facade_sha256":digest_bytes(REFERENCE.as_bytes()),"source_sha256":digest_bytes(SOURCE.as_bytes())});
    let manifest = src.parent().context("missing OS error package")?.join(MANIFEST);
    crate::save_json(&manifest, &support)?;
    let (removed, hashes) = before.compare("OS error lookup", id, p, src, r)?;
    ensure!(runtime.sha256 == Runtime::load()?.sha256, "GNU runtime changed while staging OS error reads");
    Ok((
        label,
        json!({"rule":"thread-local OS error","classification":"foreign","support":support,
        "sites":edits,"removed_imports":removed,"rust_mir_sha256":hashes,
        "limit":"GNU hosted threads only. The helper reads libc's current errno immediately. Requires a separate foreign contract and runtime check."}),
    ))
}

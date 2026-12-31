//! Keep the Linux syscall used by ordinary std::fs::rename. This matters
//! on systems where renameat2 is unavailable even for flags 0.
use crate::{
    graph::{Package, ident},
    reports::digest_bytes,
    resolve::Resolver,
    standard::facade::Before,
    storage::at,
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

pub const NAME: &str = "rt_rename";
pub const MANIFEST: &str = "rename-dependency.json";
pub const REFERENCE: &str = "pub use ::std::fs::rename;\n";
const FILES: &[(&str, &str)] = &[
    ("src/lib.rt", include_str!("rename/src/lib.rt")),
    ("src/nul.rt", include_str!("rename/src/nul.rt")),
    ("specs/Lib.antt", include_str!("rename/specs/Lib.antt")),
    ("proofs/Lib.antt", include_str!("rename/proofs/Lib.antt")),
];
const CALL: &str = "::rt_rename::rename";
#[cfg(test)]
mod tests;

pub fn candidate(rows: &str) -> bool {
    rows.lines().any(|s| s.starts_with("rename_"))
}

type Span = (usize, usize);
type Sites = BTreeMap<PathBuf, BTreeMap<Span, [String; 2]>>;

fn sites(src: &Path, rows: &str) -> Result<Sites> {
    let mut sites = Sites::new();
    for row in rows.lines().filter(|s| s.starts_with("rename_")) {
        let fields = row.split('\t').collect::<Vec<_>>();
        match fields.as_slice() {
            ["rename_site", start, end, from, to] => {
                let (file, lo) = at(src, start)?;
                let (other, hi) = at(src, end)?;
                let pair = [*from, *to].map(str::to_owned);
                ensure!(
                    file == other && lo < hi && sites.entry(file).or_default().insert((lo, hi), pair).is_none(),
                    "ambiguous rename at {start}"
                );
            }
            ["rename_block", site] => bail!("expected a direct std::fs::rename on standard paths at {site}"),
            _ => bail!("malformed rename discovery record"),
        }
    }
    Ok(sites)
}

#[derive(Default)]
struct Direct(BTreeSet<Span>);

impl<'a> Visit<'a> for Direct {
    fn visit_expr_call(&mut self, e: &'a syn::ExprCall) {
        if e.args.len() == 2
            // An outer cfg stays on the call. rustc selected this same path
            // and the same argument types in the library and test units.
            && e.attrs.iter().all(|a| a.path().is_ident("cfg"))
            && let syn::Expr::Path(p) = &*e.func
            && p.qself.is_none()
            && p.attrs.is_empty()
            && p.path.segments.iter().all(|s| s.arguments.is_none())
        {
            let range = p.span().byte_range();
            self.0.insert((range.start, range.end));
        }
        syn::visit::visit_expr_call(self, e);
    }
}

fn rewrite(src: &Path, sites: &Sites) -> Result<Vec<Value>> {
    let mut log = Vec::new();
    for (file, edits) in sites {
        let mut code = fs::read_to_string(file)?;
        let mut direct = Direct::default();
        direct.visit_file(&syn::parse_file(&code)?);
        for (&(lo, hi), pair) in edits.iter().rev() {
            ensure!(direct.0.contains(&(lo, hi)), "rename must be a direct call without macros or type arguments");
            let before = code.get(lo..hi).context("invalid rename span")?;
            ensure!(!before.contains(['\r', '\n', '/']), "multiline or commented rename path");
            log.push(json!({"file": file.strip_prefix(src)?, "byte": lo, "before": before, "after": CALL,
                            "arguments": pair}));
            code.replace_range(lo..hi, CALL);
        }
        fs::write(file, code)?;
    }
    Ok(log)
}

pub fn apply(root: &Path, src: &Path, id: &str, p: &Package, r: &Resolver<'_>, rows: &str) -> Result<(String, Value)> {
    ensure!(p.edition != "2015" && p.target_env.as_deref() == Some("gnu"), "rename needs GNU/Linux and extern prelude");
    ensure!(ident(id) != NAME && p.deps.iter().all(|key| p.extern_name(key) != NAME), "rename crate name collision");
    let found = sites(src, rows)?;
    let (other, _) = TestScope::inspect(id, p, r, || r.discover_mode(id, p, src, !p.test))?;
    let other = other.context("rename requires test inputs")?;
    ensure!(!found.is_empty() && found == sites(src, &other)?, "rename sites or types change under cfg(test)");
    let mut files = vec![];
    crate::specialize::files(src, &mut files)?;
    for file in files {
        ensure!(!fs::read_to_string(file)?.contains(NAME), "rename helper name collision");
    }
    // Rust must still invoke exactly the same function, with the same
    // arguments, through the helper's Rust re-export in both configurations.
    let before = Before::capture(found.keys().cloned().collect(), id, p, src, r)?;
    let edits = rewrite(src, &found)?;
    let label = crate::support::publish_files(root, NAME, FILES)?;
    let files: BTreeMap<_, _> = FILES.iter().map(|(name, text)| (*name, digest_bytes(text.as_bytes()))).collect();
    let support = json!({
        "library":label, "target":crate::graph::TARGET,
        "rust_facade_sha256":digest_bytes(REFERENCE.as_bytes()), "files_sha256":files
    });
    crate::save_json(&src.parent().context("missing rename package")?.join(MANIFEST), &support)?;
    let (removed, hashes) = before.compare("rename", id, p, src, r)?;
    Ok((
        label,
        json!({
            "rule":"ordinary Linux rename", "classification":"automatic", "support":support,
            "sites":edits, "removed_imports":removed, "rust_mir_sha256":hashes,
            "limit":"Direct standard paths on x86-64 GNU/Linux. Rattle's rename syscall returns negative errno. The Result carries it. Overlong names fail before the syscall. No libc errno side effect. The separate verdict check covers path preparation and syscall preconditions."
        }),
    ))
}
